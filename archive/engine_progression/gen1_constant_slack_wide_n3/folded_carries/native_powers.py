"""Slot assembly and local power evaluation on native RingRL limb buffers."""

from array import array

from .native_kernel import MASK64, addr, library


class NativePowerPlan:
    """Immutable slot metadata shared by queries at any precision.

    Each conjugate table has n elements in increasing Frobenius index. Tables
    follow stencil order. Element and result layout matches run_from_limbs.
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
            recipe_sizes.append(len(graph.recipes[i]))
            for node in graph.needed[i]:
                needed_ids.append(node)
                for prev, v in graph.recipes[i][node]:
                    parent_prev.append(prev)
                    parent_vec.append(v)
                parent_offsets.append(len(parent_vec))
            recipe_offsets.append(len(needed_ids))
            indices_flat.extend(graph.native.indices[i])
            index_offsets.append(len(indices_flat))
        self._tables = (
            vec_counts, term_offsets, term_stencil, term_conj, recipe_offsets, needed_ids,
            recipe_sizes, parent_offsets, parent_prev, parent_vec, index_offsets, indices_flat,
        )
        self._addresses = tuple(map(addr, self._tables))
        self.num_indices = len(indices_flat)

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
        mult = array("Q")
        lib = library()
        if all(0 <= m <= MASK64 for m in multipliers):
            mult.extend(multipliers)
            run, extra = lib.eval_slot_powers_wide, ()
        else:
            reduced = [m & ring.mask for m in multipliers]
            width = max(1, (max(reduced).bit_length() + 63) // 64)
            for m in reduced:
                mult.extend((m >> (64*j)) & MASK64 for j in range(width))
            run, extra = lib.eval_slot_powers_wide_limbs, (width,)
        lower = array("i", ring.lower)
        result = array("Q", [0]) * (self.num_indices * words)
        status = run(
            ring.n, ring.p, len(lower), addr(lower), self.h, self.num_stencils,
            addr(conjugates_buf), addr(mult), *self._addresses, addr(result), *extra,
        )
        if status:
            raise ValueError("native slot power evaluation failed")
        return result
