"""Slot assembly and local power evaluation on native RingRL limb buffers."""

from array import array
import ctypes as ct
from functools import lru_cache

from .native_kernel import MASK64, addr, library


@lru_cache(maxsize=32)
def _recipe_valuations(recipes):
    """Common power of two in the integer coefficients of each recipe.

    A monomial is a sorted tuple of vector IDs. Grouping identical monomials
    works for every choice of digit vectors in any commutative ring.
    """
    polys = [{(): 1}]
    lower = [0]
    for parents in recipes[1:]:
        poly = {}
        for prev, v in parents:
            for monomial, coeff in polys[prev].items():
                key = tuple(sorted((*monomial, v)))
                poly[key] = poly.get(key, 0) + coeff
        polys.append(poly)
        lower.append(min(((c & -c).bit_length() - 1 for c in poly.values()), default=0))
    return lower


def _uniform_paths(desc, offsets):
    h = len(offsets) - 1
    if not h or len(desc) % (6*h):
        return False
    for k in range(0, len(desc), 6):
        i = (k//6) % h
        if (bool(desc[k]) != (i == 0) or bool(desc[k+1]) != (i+1 == h)
                or desc[k+4] != offsets[i] or desc[k+5] != offsets[i+1]-offsets[i]):
            return False
    return True


def _multipliers(ring, multipliers):
    reduced = [m & ring.mask for m in multipliers]
    width = max(1, (max(reduced, default=0).bit_length() + 63) // 64)
    if width == 1:
        return array("Q", reduced), 1
    return array("Q", ((m >> (64*j)) & MASK64 for m in reduced for j in range(width))), width


class NativePowerPlan:
    """Immutable slot metadata shared by queries at any precision.

    The fused runner borrows either Frobenius tables or three Welch seed rows
    per stencil. The packed evaluation ABI accepts full tables in stencil order.
    """

    def __init__(self, graph, rows, num_stencils):
        self.h = len(rows)
        self.num_stencils = num_stencils
        vec_counts, term_offsets = array("i"), array("i", [0])
        term_stencil, term_conj = array("i"), array("i")
        recipe_offsets, needed_ids = array("i", [0]), array("i")
        recipe_sizes, parent_offsets = array("i"), array("i", [0])
        parent_prev, parent_vec = array("i"), array("i")
        index_offsets, indices_flat = array("i", [0]), array("i")
        recipe_chunks = {}
        for i, row in enumerate(rows):
            terms = {v: [] for v in graph.vectors[i]}
            for v, t, j in row:
                if v in terms:
                    terms[v].append((t, j))
            vec_counts.append(len(terms))
            for group in terms.values():
                for t, j in group:
                    term_stencil.append(t)
                    term_conj.append(j)
                term_offsets.append(len(term_conj))
            recipes, nodes = graph.recipes[i], graph.needed[i]
            recipe_sizes.append(len(recipes))
            key = id(recipes), tuple(nodes)
            chunk = recipe_chunks.get(key)
            if chunk is None:
                ends, prevs, vecs = array("i"), array("i"), array("i")
                for node in nodes:
                    for parent, v in recipes[node]:
                        prevs.append(parent)
                        vecs.append(v)
                    ends.append(len(vecs))
                chunk = recipe_chunks[key] = ends, prevs, vecs
            ends, prevs, vecs = chunk
            base = len(parent_prev)
            parent_offsets.extend(base+end for end in ends)
            parent_prev.extend(prevs)
            parent_vec.extend(vecs)
            needed_ids.extend(nodes)
            recipe_offsets.append(len(needed_ids))
            indices_flat.extend(graph.native.indices[i])
            index_offsets.append(len(indices_flat))
        self._tables = (
            vec_counts, term_offsets, term_stencil, term_conj, recipe_offsets, needed_ids,
            recipe_sizes, parent_offsets, parent_prev, parent_vec, index_offsets, indices_flat,
        )
        self._addresses = tuple(map(addr, self._tables))
        self.num_indices = len(indices_flat)
        self.graph = g = graph.native
        # carry_slot_precision validates the uniform path layout while planning
        # Welch graphs. Generic graphs do that check once in Python.
        welch = getattr(graph, "_welch", False)
        self.uniform = welch or (hasattr(g, "desc") and _uniform_paths(g.desc, index_offsets))
        self.welch = welch
        self.local_v2 = None
        if welch:
            # Deduplicate a shared recipe DAG within the plan. Across plans
            # the cache key includes every parent, so edits invalidate it.
            by_identity = {}
            self.local_v2 = array("i")
            for recipes, ids in zip(graph.recipes, g.indices):
                v2 = by_identity.get(id(recipes))
                if v2 is None:
                    v2 = _recipe_valuations(tuple(tuple(parents) for parents in recipes))
                    by_identity[id(recipes)] = v2
                self.local_v2.extend(v2[j] for j in ids)

    def orbit_precision(self, ring, J):
        if self.local_v2 is None:
            return ring.p
        g = self.graph
        precision = library().carry_slot_precision_view(
            ring.n, J, ring.p, len(g.desc)//6, *g.native_addresses(),
            g.factor_W, addr(g.factors), self.h, *self._addresses[-2:], addr(self.local_v2))
        if precision == 0:
            self.uniform = False
            return ring.p
        if not 1 <= precision <= ring.p:
            raise ValueError("native precision planning failed")
        return precision

    def evaluate_and_run(self, ring, orbit_ring, orbits, multipliers, J, scalar, *,
                         threads=1, compact=False, slot_limit=0):
        """Borrow a table, Welch seeds, a repeated row, or None (zero) for each stencil."""
        if not (1 <= ring.n < 2**31 and 1 <= orbit_ring.p <= ring.p < 2**31
                and ring.n == orbit_ring.n and 0 <= J < 2**31):
            raise ValueError("invalid native ring or moment dimensions")
        if len(orbits) != self.num_stencils or len(multipliers) != self.num_stencils:
            raise ValueError("one orbit and multiplier per stencil required")
        words = ring.n * ((orbit_ring.p+63)//64)
        pointers = (ct.c_void_p * self.num_stencils)()
        repeated = array("i", [0]) * self.num_stencils
        for t, orbit in enumerate(orbits):
            if orbit is None:
                continue
            if not isinstance(orbit, array) or orbit.typecode != "Q" or orbit.itemsize != 8:
                raise TypeError("conjugate orbits must be array('Q')")
            if self.welch and orbit_ring.p <= 64 and len(orbit) == 3*words:
                repeated[t] = 2  # C_0, C_h, C_{2h}
            elif len(orbit) == words:
                repeated[t] = 1
            elif len(orbit) != words*ring.n:
                raise ValueError("conjugate orbit has incorrect length")
            pointers[t] = addr(orbit)
        mult, width = _multipliers(orbit_ring, multipliers)
        g = self.graph
        lower = array("i", ring.lower)
        if compact and orbit_ring.p >= ring.p:
            raise ValueError("compact moments require a certified narrow plan")
        stride = 3 if compact else ring.n*((ring.p+63)//64)
        result = array("Q", [0]) * ((J+1)*stride)
        elapsed = ct.c_double()
        status = library().carry_eval_and_run_threaded(
            ring.n, J, ring.p, len(lower), addr(lower), len(g.desc)//6,
            *g.native_addresses(), g.factor_W, addr(g.factors),
            self.h, self.num_stencils, pointers, addr(repeated), addr(mult), width,
            *self._addresses, orbit_ring.p, addr(self.local_v2) if self.local_v2 else None,
            addr(result), int(scalar), threads, int(compact), slot_limit, ct.byref(elapsed))
        if status:
            raise ValueError("native fused slot evaluation and contraction failed")
        if slot_limit:
            return elapsed.value
        if compact:
            words = iter(result)
            return [(unit + (value << shift)) & ring.mask
                    for unit, value, shift in zip(words, words, words)]
        return result

    def evaluate(self, ring, conjugates_buf, multipliers):
        """Return packed selected powers as array('Q') for this ring and plan."""
        if not (1 <= ring.n < 2**31 and 1 <= ring.p < 2**31):
            raise ValueError("n and L must fit the native slot evaluator ABI")
        if not isinstance(conjugates_buf, array) or conjugates_buf.typecode != "Q":
            raise TypeError("conjugates_buf must be a flat array('Q')")
        W = (ring.p + 63) // 64
        words = ring.n * W
        if conjugates_buf.itemsize != 8 or len(conjugates_buf) != self.num_stencils * ring.n * words:
            raise ValueError("conjugates_buf has the wrong number or size of limbs")
        if len(multipliers) != self.num_stencils:
            raise ValueError("one multiplier per stencil required")
        mult, width = _multipliers(ring, multipliers)
        run = library().eval_slot_powers_wide_limbs
        lower = array("i", ring.lower)
        result = array("Q", [0]) * (self.num_indices * words)
        status = run(
            ring.n, ring.p, len(lower), addr(lower), self.h, self.num_stencils,
            addr(conjugates_buf), addr(mult), *self._addresses, addr(result), width,
        )
        if status:
            raise ValueError("native slot power evaluation failed")
        return result
