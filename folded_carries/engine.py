"""Exact physical H-phase-H amplitudes via folded 2-adic cyclic carries.

All public bit masks are little-endian. Supports:
  - FoldedPower: Welch (b=2, delta=1), Niho1 (b=4, delta=1), Niho2 (b=4, delta=3),
    and Dobbertin (b=5, delta=0);
  - QuadraticPower: Gold and general Kasami via quadratic pullback;
  - FastTeich: order-2, 4, 8 Teichmuller character sums;
  - FastLaurent: Laurent-coupled trilinear field centers.
"""

import os
from array import array
from collections import defaultdict
from fractions import Fraction
from functools import cached_property, lru_cache
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
from secrets import randbits

from . import samplers as old
from .native_kernel import (
    MASK64,
    NativeGraph,
    NativeTeichContext,
    library,
    pack_elements,
    plan_small_dimensions,
    plan_welch_native,
    scalar_moments,
)
from .welch_automaton import BULK, SEAM, needed_recipes, plan_welch_python, welch_recipes

Field, Cyclo, ONE, ZERO = old.BinaryField, old.Cyclo, old.ONE, old.ZERO
bits, parity, matvec = old.bits, old.parity, old.matvec


def physical_mask(field, coefficient):
    """Map field element c to its physical binary trace mask <x, mask> = Tr(c x)."""
    return sum(field.trace(field.mul(coefficient, 1 << i)) << i for i in range(field.degree))


class QuadraticPower:
    """Gold, or Kasami after its permutation substitution. Labels are physical."""

    def __init__(self, modulus, a, k, family):
        self.field = f = Field(modulus)
        self.n = n = f.degree
        old.check_word(a, n)
        if family not in ("Gold", "Kasami") or type(k) is not int or k < 0:
            raise ValueError("expected Gold or Kasami and nonnegative integer k")
        self.family, self.a, self.k = family, a, k
        t = 1 << (k % n)
        if family == "Kasami" and gcd(t + 1, (1 << n) - 1) != 1:
            raise ValueError("Kasami substitution is not a permutation")
        self.ab = n % 2 == 1 and gcd(n, k) == 1
        self.d = t + 1 if family == "Gold" else t * t - t + 1
        trace = physical_mask(f, a)
        basis = [1 << i for i in range(n)]

        def frobenius(i):
            return [f.pow(x, 1 << (i % n)) for x in basis]

        leading = frobenius(k if family == "Gold" else 3 * k)
        pull = None if family == "Gold" else frobenius(k)

        def entry(i, j):
            return parity(trace & f.mul(leading[i], basis[j])), (
                f.mul(pull[i], basis[j]) if pull else (basis[i] if i == j else 0)
            )

        self.single = [entry(i, i) for i in range(n)]
        self.cross = []
        neighbors = [0] * n
        for i, j in combinations(range(n), 2):
            s, v = entry(i, j)
            t_bit, w = entry(j, i)
            self.cross.append((i, j, s ^ t_bit, v ^ w))
            if s ^ t_bit:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
        if family == "Gold":
            radical = old.Span(neighbors).kernel
            rhs = sum(parity(trace & f.pow(x, self.d)) << j for j, x in enumerate(radical))
            equations = old.Span([old.characters(radical, x) for x in basis])
            self.offset, self.free = equations.solve(rhs), equations.kernel

    def walsh(self, y):
        old.check_word(y, self.n)
        linear = sum((s ^ parity(y & x)) << i for i, (s, x) in enumerate(self.single))
        neighbors = [0] * self.n
        for i, j, s, x in self.cross:
            if s ^ parity(y & x):
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
        return old.quadratic_sum(linear, neighbors)

    def amplitude(self, y):
        return Fraction(self.walsh(y), 1 << self.n)

    def probability(self, y):
        return self.amplitude(y) ** 2

    def sample(self, getbits=randbits):
        if self.family == "Gold":
            return self.offset ^ matvec(self.free, getbits(len(self.free)))
        if not self.a:
            return 0
        if not self.ab:
            while True:
                y = getbits(self.n)
                if getbits(2 * self.n) < self.walsh(y) ** 2:
                    return y
        while True:
            y = getbits(self.n)
            if self.walsh(y):
                return y


class FastRing(old.LiftRing):
    """Kronecker-packed polynomial lift ring Z/(2^L)[X]/(F(X)) with native Teichmuller lifting."""

    def __init__(self, f, precision, *, native=True):
        super().__init__(f, precision)
        self._use_native = native and precision > 0

    @cached_property
    def lanes(self):
        return self.pack([self.mask] * self.n)

    @cached_property
    def shifts(self):
        return [i * self.stride for i in range(2 * self.n - 1)]

    @cached_property
    def _teich_context(self):
        if self._use_native and library() is not None:
            return NativeTeichContext(self.n, self.p, self.lower)
        return None

    def teich(self, a):
        if not isinstance(a, int) or not 0 <= a < (1 << self.n):
            return super().teich(a)
        if a <= 1:
            return int(a) & self.mask
        if self._teich_context is None:
            return super().teich(a)
        return self._teich_context.lift_packed(a, self.stride)

    def _python_conjugates(self, c):
        value = super().teich(c)
        yield value
        for _ in range(1, self.n):
            value = self.mul(value, value)
            yield value

    def conjugates(self, c):
        """Return all Frobenius conjugates as Kronecker-packed ring elements."""
        old.check_word(c, self.n)
        if c <= 1:
            return [int(c) & self.mask] * self.n
        if self._teich_context is None:
            return list(self._python_conjugates(c))
        return self._teich_context.conjugates_packed(c, self.stride)

    def conjugates_limbs(self, c):
        """Return a fresh array('Q') of n consecutive coefficient-major lifts."""
        old.check_word(c, self.n)
        words = (self.p + 63) // 64
        if words == 0:
            return array("Q")
        if c <= 1:
            row = array("Q", [0]) * (self.n * words)
            row[0] = c
            return row * self.n
        if self._teich_context is not None:
            return self._teich_context.conjugates_limbs(c)
        out = array("Q")
        for value in self._python_conjugates(c):
            for coeff in self.unpack(value):
                for _ in range(words):
                    out.append(coeff & MASK64)
                    coeff >>= 64
        return out

    def add(self, a, b):
        return (a + b) & self.lanes

    def scale(self, a, b):
        return (a * (b & self.mask)) & self.lanes

    def mul(self, a, b):
        if a <= self.mask or b <= self.mask:
            return (a * b) & self.lanes
        packed = a * b
        coeff = [(packed >> shift) & self.mask for shift in self.shifts]
        for i in range(2 * self.n - 2, self.n - 1, -1):
            high = coeff[i]
            for j in self.lower:
                coeff[i - self.n + j] -= high
        return sum((c & self.mask) << s for c, s in zip(coeff[: self.n], self.shifts))


def interpolation(p, order):
    limit = order // 2 * p - 1
    row = [1]
    weight = ONE
    table = []
    for j in range(limit + 1):
        v = j - j.bit_count()
        unit = pow(factorial(j) >> v, -1, 1 << p)
        table.append((row, v, unit, weight))
        row = [-j * row[0]] + [row[i - 1] - j * row[i] for i in range(1, j + 1)] + [1]
        weight = weight * (old.ROOT[8 // order] - ONE)
    return table


def close_carries(E, h, delta):
    """Return the unique signed start vector, or None if the path cannot close."""
    B = 1 << h
    period = (1 << (len(E) * h + delta)) - 1
    first, rem = divmod(sum(x << (i * h) for i, x in enumerate(E)), period)
    if rem:
        return None
    starts = []
    c = first
    for x in E:
        starts.append(c)
        c, r = divmod(c + x, B)
        if r:
            raise ArithmeticError("nonintegral carry at a divisible endpoint")
    if c != first << delta:
        raise ArithmeticError("twisted closure")
    return tuple(starts)


def folded_digits(stencils, h, delta):
    b = len(stencils[0])
    rows = [[] for _ in range(h)]
    for i in range(b * h + delta):
        block, slot = divmod(i, h)
        for t, stencil in enumerate(stencils):
            v = [0] * b
            if i >= b * h:
                slot = 0
                v = [x << (i - b * h) for x in stencil]
            else:
                for j, x in enumerate(stencil):
                    v[(block + j) % b] += x if block + j >= b else x << delta
            rows[slot].append((tuple(v), t, i))
    return rows


class DigitGraph:
    """Layered carry graph for a folded digit alphabet (direct O(n) automaton for Welch)."""

    def __init__(self, rows, J, delta, *, native=True, order=2, ring_bits=None):
        if type(J) is not int or J < 0:
            raise ValueError("moment degree limit J must be a nonnegative integer")
        h = len(rows)
        # folded_digits emits the two Welch stencils in this exact digit order.
        if (
            h >= 2
            and delta == 1
            and order == 2
            and J in (h + 1, h + 2)
            and all(
                tuple(v for v, _, _ in row) == (BULK if i else SEAM)
                for i, row in enumerate(rows)
            )
        ):
            self._init_welch(h, J - h - 1, native)
            return
        self._init_generic(rows, J, delta, native=native)

    def _init_welch(self, h, slack, native):
        self._welch = True
        seam, bulk = welch_recipes(h, slack)
        self.recipes = [seam] + [bulk] * (h - 1)
        self.vectors = [SEAM] + [BULK] * (h - 1)
        if native and library() is not None:
            self.graphs = []
            self.native = plan_welch_native(h, slack)
            indices = self.native.indices
            starts = self.native.num_starts
            self.live = self.native.live_states
            self.edges = len(self.native.edges) // 4
        else:
            self.native = None
            self.graphs, indices, self.live = plan_welch_python(h, slack)
            starts = len(self.graphs)
            self.edges = sum(len(edges) for path in self.graphs for _, edges in path)
        self.reached, self.candidates = self.live, self.edges
        self.stats = dict(
            starts=starts,
            live_states=self.live,
            live_edges=self.edges,
            forward_states=self.reached,
            forward_edges=self.candidates,
        )
        self.needed = []
        closures = {}
        for recipes, ids in zip(self.recipes, indices):
            key = id(recipes), tuple(ids)
            if key not in closures:
                closures[key] = needed_recipes(recipes, ids)
            self.needed.append(closures[key].copy())

    def _init_generic(self, rows, J, delta, *, native):
        self._welch = False
        h, b = len(rows), len(rows[0][0][0])
        B = 1 << h
        period = (1 << (h * b + delta)) - 1
        vectors = [tuple(dict.fromkeys(v for v, _, _ in row)) for row in rows]
        extrema = [[(0, 0)] * b for _ in range(h + 1)]
        for i in reversed(range(h)):
            for j in range(b):
                lo, hi = extrema[i + 1][j]
                col = [v[j] for v in vectors[i]]
                extrema[i][j] = min(2 * lo, min(col)), max(2 * hi, max(col))
        weighted = [
            sum(x << (j * h + i) for j, x in enumerate(v))
            for i, row in enumerate(vectors)
            for v in row
        ] + [0]
        lo = -((-J * min(weighted)) // period)
        hi = J * max(weighted) // period
        ranges = [range(lo, hi + 1)]
        for a, z in extrema[0][:-1]:
            lo, hi = -((-(lo + a * J)) // B), (hi + z * J) // B
            ranges.append(range(lo, hi + 1))

        self.recipes, bins, lookup = [], [], []
        recipe_cache = {}
        for vecs in vectors:
            cached = recipe_cache.get(vecs)
            if cached is not None:
                recipes, by_parity, levels = cached
            else:
                levels = [{(0,) * b: 0}]
                recipes = [()]
                by_parity = defaultdict(list)
                by_parity[(0,) * b].append((0, (0,) * b, 0))
                for k in range(1, J + 1):
                    parents = defaultdict(list)
                    for u, idx in levels[-1].items():
                        for vi, v in enumerate(vecs):
                            w = tuple(x + y for x, y in zip(u, v))
                            parents[w].append((idx, vi))
                    level = {}
                    for w, terms in parents.items():
                        idx = len(recipes)
                        recipes.append(terms)
                        level[w] = idx
                        by_parity[tuple(x % 2 for x in w)].append((k, w, idx))
                    levels.append(level)
                recipe_cache[vecs] = (recipes, by_parity, levels)
            bins.append(by_parity)
            lookup.append(levels)
            self.recipes.append(recipes)

        self.vectors = vectors
        self.graphs = []
        self.reached = self.live = self.candidates = self.edges = 0

        max_coord = max((abs(x) for row in vectors for v in row for x in v), default=0)
        total_starts = prod(len(r) for r in ranges)
        max_start = max((max(abs(r.start), abs(r.stop - 1)) for r in ranges if r), default=0)
        use_native_plan = (
            native
            and library() is not None
            and b <= 2
            and h <= 120
            and delta < 12
            and 1 <= J < 128
            and max_coord * J < (1 << 20)
            and max_start < (1 << 20)
            and total_starts <= 10_000_000
        )
        nstarts = 0
        self.native = None
        if use_native_plan:
            packed = plan_small_dimensions(
                h, b, delta, J, ranges, extrema, bins, [len(r) for r in self.recipes], vectors
            )
            if packed is not None:
                self.native, nstarts, self.live, self.reached, self.edges, self.candidates = packed
            else:
                use_native_plan = False

        for start in () if use_native_plan else product(*ranges):
            target = (*start[1:], start[0] << delta)
            levels = [{(start, 0): 0}]
            history = []
            for i in range(h - 1):
                nxt = {}
                edges = []
                scale = 1 << (h - 1 - i)
                bounds = extrema[i + 1]
                for (c, used), src in levels[-1].items():
                    for k, v, idx in bins[i][tuple(x % 2 for x in c)]:
                        left = J - used - k
                        if left < 0:
                            break
                        w = tuple((x + y) // 2 for x, y in zip(v, c))
                        if any(
                            not a * left <= scale * z - u <= hi * left
                            for u, z, (a, hi) in zip(w, target, bounds)
                        ):
                            continue
                        dest = nxt.setdefault((w, used + k), len(nxt))
                        edges.append((src, dest, idx, comb(used + k, k)))
                self.candidates += len(edges)
                history.append(edges)
                levels.append(nxt)
                if not nxt:
                    break
            if len(levels) != h:
                continue
            final = []
            for (c, used), src in levels[-1].items():
                v = tuple(2 * z - x for z, x in zip(target, c))
                for k in range(J - used + 1):
                    idx = lookup[-1][k].get(v)
                    if idx is not None:
                        final.append((src, used + k, idx, comb(used + k, k)))
            self.reached += sum(map(len, levels))
            if not final:
                continue
            live = {e[0] for e in final}
            kept = [final]
            for layer in reversed(history):
                valid = [e for e in layer if e[1] in live]
                kept.append(valid)
                live = {e[0] for e in valid}
            compact = []
            for i, layer in enumerate(reversed(kept)):
                sources = {x: j for j, x in enumerate(sorted({e[0] for e in layer}))}
                dests = {x: j for j, x in enumerate(sorted({e[1] for e in layer}))}
                last = i == h - 1
                compact.append(
                    (
                        J + 1 if last else len(dests),
                        [(sources[s], d if last else dests[d], idx, f) for s, d, idx, f in layer],
                    )
                )
                self.live += len(sources)
                self.edges += len(layer)
            self.graphs.append(compact)

        self.stats = dict(
            starts=nstarts if use_native_plan else len(self.graphs),
            forward_states=self.reached,
            live_states=self.live,
            live_edges=self.edges,
            forward_edges=self.candidates,
        )
        self.needed = []
        for i, recipes in enumerate(self.recipes):
            ids = (
                set(self.native.indices[i])
                if use_native_plan
                else {edge[2] for graph in self.graphs for edge in graph[i][1]}
            )
            for j in reversed(range(1, len(recipes))):
                if j in ids:
                    ids.update(parent for parent, _ in recipes[j])
            self.needed.append(sorted(ids - {0}))
        if not use_native_plan and native and library() is not None:
            self.native = NativeGraph(self)

    def powers(self, ring, i, coeff):
        values = [1] + [0] * (len(self.recipes[i]) - 1)
        scalar = all(x <= ring.mask for x in coeff)
        for j in self.needed[i]:
            terms = self.recipes[i][j]
            if scalar:
                values[j] = sum(values[p] * coeff[v] for p, v in terms) & ring.mask
            else:
                acc = 0
                for p, v in terms:
                    acc = ring.add(acc, ring.mul(values[p], coeff[v]))
                values[j] = acc
        return values

    def run(self, ring, powers, J):
        if self.native is not None:
            return self.native.run(ring, powers, J)
        moments = [0] * (J + 1)
        scalar = all(max(row) <= ring.mask for row in powers)
        for graph in self.graphs:
            prev = [1]
            for i, (size, edges) in enumerate(graph):
                nxt = [0] * size if i + 1 < len(graph) else moments
                local = powers[i]
                if scalar:
                    for src, dst, idx, factor in edges:
                        nxt[dst] = (nxt[dst] + prev[src] * local[idx] * factor) & ring.mask
                else:
                    for src, dst, idx, factor in edges:
                        term = ring.mul(prev[src], local[idx])
                        nxt[dst] = (nxt[dst] + ring.scale(term, factor)) & ring.lanes
                prev = nxt
        return moments


class ShortBlockGraph:
    """Two-term sparse join for short four/five-coordinate blocks (Niho / Dobbertin)."""

    def __init__(self, rows, J, delta):
        h, b = len(rows), len(rows[0][0][0])
        n = b * h + delta
        M = (1 << n) - 1
        sides = [[], []]
        for slot, row in enumerate(rows):
            for vec, t, i in row:
                E = tuple(v << slot for v in vec)
                sides[t].append((E, 1 << i))
        max_coord = max(abs(x) for side in sides for E, _ in side for x in E)
        radix = 1 << (2 * max_coord * J + 2).bit_length()

        def encode(E):
            return sum(v * radix**j for j, v in enumerate(E))

        def decode(word):
            E = []
            for _ in range(b):
                r = (word + radix // 2) % radix - radix // 2
                E.append(r)
                word = (word - r) // radix
            return E

        tables = []
        self.stats = dict(forward_states=0, live_states=0, live_edges=0, starts=0)
        for side in sides:
            terms = [(encode(E), u) for E, u in side]
            table = []
            current = {(0, 0): 1}
            for k in range(J + 1):
                layer = defaultdict(list)
                nxt = defaultdict(int)
                for (word, exponent), weight in current.items():
                    E = decode(word)
                    sig = sum(x << (j * h) for j, x in enumerate(E)) % M
                    layer[sig].append((exponent, weight, word))
                    if k < J:
                        for shift, u in terms:
                            nxt[word + shift, (exponent + u) % M] += weight
                self.stats["forward_states"] += len(current)
                table.append(layer)
                current = nxt
            tables.append(table)

        weights = defaultdict(lambda: defaultdict(int))
        starts = set()
        alive = set()
        for l, left in enumerate(tables[0]):
            for r, right in enumerate(tables[1][: J - l + 1]):
                factor = comb(l + r, l)
                keys = left.keys() if len(left) <= len(right) else ((-s) % M for s in right)
                for sig in keys:
                    other = right.get((-sig) % M)
                    if sig not in left or not other:
                        continue
                    for a, v, wa in left[sig]:
                        for beta, w, wb in other:
                            c = close_carries(decode(wa + wb), h, delta)
                            if c is None:
                                raise ArithmeticError("nonclosing projected path")
                            starts.add(c)
                            alive.update(((0, l, a, wa), (1, r, beta, wb)))
                            weights[a, beta][l, r] += v * w * factor
                            self.stats["live_edges"] += 1
        self.stats.update(starts=len(starts), live_states=len(alive))
        self.columns = [
            (a, beta, [(l, r, v) for (l, r), v in row.items()])
            for (a, beta), row in weights.items()
        ]

    def run(self, ring, conjugates, multipliers, J):
        def powers(table, exponents):
            out = {0: 1}
            for x in exponents:
                y = x
                stack = []
                while y not in out:
                    stack.append(y)
                    y &= y - 1
                for y in reversed(stack):
                    out[y] = ring.mul(out[y & (y - 1)], table[(y & -y).bit_length() - 1])
            return out

        aa = powers(conjugates[0], (a for a, _, _ in self.columns))
        bb = powers(conjugates[1], (b for _, b, _ in self.columns))
        moments = [0] * (J + 1)
        for a, b, row in self.columns:
            coeff = ring.mul(aa[a], bb[b])
            for l, r, v in row:
                if (l and not conjugates[0][0]) or (r and not conjugates[1][0]):
                    continue
                scale = v if multipliers == (1, 1) else v * multipliers[0] ** l * multipliers[1] ** r
                moments[l + r] = ring.add(moments[l + r], ring.scale(coeff, scale))
        return moments


def _thread_count(threads):
    if threads is None:
        threads = int(os.environ.get("FOLDED_CARRIES_THREADS", "1"))
    if type(threads) is not int or not 1 <= threads < 2**31:
        raise ValueError("threads must be a positive C int")
    return threads


class FoldedCarryEngine:
    """Query-independent folded 2-adic cyclic-carry engine for a signed stencil.

    threads chooses the worker count for each native slot-major query. Omitting
    it uses FOLDED_CARRIES_THREADS, which defaults to one.
    """

    def __init__(
        self,
        field,
        h,
        delta,
        stencils,
        order=2,
        bound=None,
        *,
        limit=None,
        ring_bits=None,
        native=True,
        threads=None,
    ):
        self.threads = _thread_count(threads)
        self.field = field
        b = len(stencils[0])
        if not (
            1 <= b <= 5
            and h >= 1
            and delta >= 0
            and b * h + delta == field.degree
            and all(len(s) == b for s in stencils)
            and order in (2, 4, 8)
        ):
            raise ValueError("inconsistent folded stencil, field degree or character order")
        self.h, self.delta, self.stencils, self.order = h, delta, tuple(stencils), order
        self.p = (bound if bound is not None else (1 << field.degree) - 1).bit_length() + 1
        self.table = None if limit is not None else interpolation(self.p, order)
        self.J = len(self.table) - 1 if limit is None else limit
        guard_bits = (self.p + self.J - self.J.bit_count()) if ring_bits is None else ring_bits
        self.ring = FastRing(field, guard_bits, native=native)
        self.rows = folded_digits(stencils, h, delta)
        self.short = b >= 3 and h <= 3 and len(stencils) == 2 and order == 2
        self.graph = (
            ShortBlockGraph(self.rows, self.J, delta)
            if self.short
            else DigitGraph(self.rows, self.J, delta, native=native, order=order, ring_bits=self.ring.p)
        )
        self.stats = self.graph.stats
        self.last_powers = [None] * h
        self.conjugates = lru_cache(maxsize=2 * field.degree + 4)(self._conjugates)
        self.native_powers = None
        self._borrowed_orbit = None
        if not self.short and self.graph.native is not None and library() is not None:
            from .native_powers import NativePowerPlan

            self.native_powers = NativePowerPlan(self.graph, self.rows, len(stencils))
            orbit_bits = self.native_powers.orbit_precision(self.ring, self.J)
            self._orbit_ring = (self.ring if orbit_bits == self.ring.p else
                                FastRing(field, orbit_bits, native=native))
            self._conjugate_limbs = self._limb_cache(self.ring)
            self._set_streaming(self.native_powers.welch and orbit_bits <= 64 and field.degree >= 257)

    def set_threads(self, threads):
        """Use this many native contraction workers per query."""
        self.threads = _thread_count(threads)

    def _set_streaming(self, enabled):
        ring = self._orbit_ring
        self._borrowed_orbit = None
        if enabled:
            if not self.native_powers.welch or ring.p > 64:
                raise ValueError("streaming requires a narrow Welch orbit")
            self._query_orbit = lru_cache(maxsize=2)(ring._teich_context.welch_seeds)
        else:
            self._query_orbit = (self._conjugate_limbs if ring is self.ring else
                                 self._limb_cache(ring))
        self._streaming = enabled

    def _probe_slots(self, coefficients, slot_count=55):
        if not 6 <= slot_count < self.h or self._orbit_ring.p >= self.ring.p:
            raise ValueError("probe requires a narrow query with at least six nonterminal slots")
        return self.native_powers.evaluate_and_run(
            self.ring, self._orbit_ring, [self._orbit(c) for c in coefficients],
            (1,) * len(coefficients), self.J, False, threads=self.threads,
            compact=True, slot_limit=slot_count)

    def _limb_cache(self, ring):
        words = ring.n * ring.n * ((ring.p+63)//64)
        # Retain the active stencils and bound extra cached orbits to 256 MiB.
        capacity = max(len(self.stencils),
                       min(2*ring.n+4, 33_554_432 // max(1, words)))
        return lru_cache(maxsize=capacity)(ring.conjugates_limbs)

    def _orbit(self, c):
        old.check_word(c, self.field.degree)
        if self._borrowed_orbit is not None and self._borrowed_orbit[0] == c:
            return self._borrowed_orbit[1]
        if c == 0:
            return None
        if c == 1:
            ring = self._orbit_ring
            row = array("Q", [0]) * (ring.n * ((ring.p+63)//64))
            row[0] = 1
            return row
        return self._query_orbit(c)

    def _conjugates(self, c):
        return self.ring.conjugates(c)

    def warm_conjugates(self, c, *, source=None):
        """Pre-populate the query orbit, borrowing a compatible higher-precision lift."""
        if self.native_powers is not None:
            if self.native_powers.uniform:
                if (source is not None and source.native_powers is not None
                        and source.native_powers.uniform and self._streaming == source._streaming
                        and self.field.modulus == source.field.modulus
                        and self._orbit_ring.p <= source._orbit_ring.p
                        and (self._orbit_ring.p-1)//64 == (source._orbit_ring.p-1)//64):
                    # Slot assembly reduces every coefficient to its destination
                    # precision. Equal limb strides allow direct use of the lift.
                    self._borrowed_orbit = (c, source._orbit(c))
                else:
                    self._borrowed_orbit = (c, self._orbit(c))
            else:
                self._conjugate_limbs(c)
        else:
            self.conjugates(c)

    def moments(self, coefficients, multipliers=None):
        if len(coefficients) != len(self.stencils):
            raise ValueError("one coefficient per stencil required")
        mult = tuple(multipliers if multipliers is not None else [1] * len(coefficients))
        if len(mult) != len(coefficients):
            raise ValueError("one multiplier per stencil required")
        if self.native_powers is not None:
            if self.native_powers.uniform:
                orbits = [self._orbit(c) for c in coefficients]
                compact = self._orbit_ring.p < self.ring.p
                raw = self.native_powers.evaluate_and_run(
                    self.ring, self._orbit_ring, orbits, mult, self.J, all(c <= 1 for c in coefficients),
                    threads=self.threads, compact=compact)
                return self._descend(raw if compact else scalar_moments(self.ring, raw))
            if len(coefficients) == 1:
                tables = self._conjugate_limbs(coefficients[0])
            else:
                tables = array("Q")
                for c in coefficients:
                    tables.extend(self._conjugate_limbs(c))
            return self.moments_from_limbs(tables, mult, scalar=all(c <= 1 for c in coefficients))
        conj = [self.conjugates(c) for c in coefficients]
        ring = self.ring
        if self.short:
            return self._descend(self.graph.run(ring, conj, mult, self.J))
        graph = self.graph
        tables = []
        for i, row in enumerate(self.rows):
            poly = dict.fromkeys(graph.vectors[i], 0)
            for v, t, j in row:
                if v in poly:
                    poly[v] = ring.add(poly[v], ring.scale(conj[t][j], mult[t]))
            coeff = tuple(poly.values())
            key = (id(graph), coeff)
            cache = self.last_powers[i]
            if cache is None or cache[0] != key:
                cache = self.last_powers[i] = key, graph.powers(ring, i, coeff)
            tables.append(cache[1])
        return self._descend(graph.run(ring, tables, self.J))

    def moments_from_limbs(self, conjugates_buf, multipliers=None, scalar=False):
        """Evaluate native slot powers and contract a flat RingRL conjugate table.

        Layout is [stencil][conjugate][coefficient][little-endian limb]. Set
        scalar only when every conjugate belongs to the scalar subring.
        """
        if self.native_powers is None:
            raise ValueError("native DigitGraph required for limb-buffer evaluation")
        if multipliers is None:
            multipliers = (1,) * len(self.stencils)
        local = self.native_powers.evaluate(self.ring, conjugates_buf, multipliers)
        raw = self.graph.native.run_from_limbs(self.ring, local, self.J, scalar)
        return self._descend(scalar_moments(self.ring, raw))

    def _descend(self, raw):
        if any(c > self.ring.mask for c in raw):
            raise ArithmeticError("moment did not descend to the scalar subring")
        factor = -1 if self.ring.p <= self.field.degree else (1 << self.field.degree) - 1
        return [v * factor & self.ring.mask for v in raw]

    def character(self, coefficients, multipliers=None):
        if self.table is None or self.J != len(self.table) - 1:
            raise ValueError("moment-test truncation cannot certify a character")
        needed_bits = self.p + self.J - self.J.bit_count()
        if self.ring.p < needed_bits:
            raise ValueError(
                f"insufficient guard precision for certified character evaluation ({self.ring.p} < {needed_bits})"
            )
        moments = self.moments(coefficients, multipliers)
        mod = 1 << self.p
        result = [0] * 4
        for row, v, unit, weight in self.table:
            num = sum(x * y for x, y in zip(row, moments)) & self.ring.mask
            if num % (1 << v):
                raise ArithmeticError("nonintegral binomial")
            value = ((num >> v) * unit) % mod
            for i, w in enumerate(weight.c):
                result[i] += value * w
        return Cyclo(tuple((x + mod // 2) % mod - mod // 2 for x in result))


def _gf_inv(f, a):
    return f.pow(a, (1 << f.degree) - 2)


def _gf_poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _gf_poly_mul(f, p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] ^= f.mul(a, b)
    return _gf_poly_trim(out)


def _gf_poly_mod(f, p, m):
    r = list(p)
    dm = len(m) - 1
    inv_lead = _gf_inv(f, m[-1])
    while len(r) - 1 >= dm and any(r):
        coef = f.mul(r[-1], inv_lead)
        shift = len(r) - 1 - dm
        for i, c in enumerate(m):
            if c:
                r[shift + i] ^= f.mul(coef, c)
        _gf_poly_trim(r)
    return r


def _gf_poly_gcd(f, a, b):
    a, b = _gf_poly_trim(list(a)), _gf_poly_trim(list(b))
    while len(b) > 1 or b[0]:
        a, b = b, _gf_poly_mod(f, a, b)
    inv_lead = _gf_inv(f, a[-1])
    return [f.mul(c, inv_lead) for c in a]


def _gf_poly_split_roots(f, poly):
    """Deterministically find all roots in F_{2^n} of a squarefree split polynomial."""
    poly = _gf_poly_trim(list(poly))
    deg = len(poly) - 1
    if deg == 0:
        return []
    if deg == 1:
        return [f.mul(poly[0], _gf_inv(f, poly[1]))]
    for k in range(f.degree):
        alpha = 1 << k
        cur = [0, alpha]
        tr_p = [0]
        for _ in range(f.degree):
            if len(cur) > len(tr_p):
                tr_p += [0] * (len(cur) - len(tr_p))
            for i, c in enumerate(cur):
                tr_p[i] ^= c
            tr_p = _gf_poly_trim(tr_p)
            cur = _gf_poly_mod(f, _gf_poly_mul(f, cur, cur), poly)
        g = _gf_poly_gcd(f, poly, tr_p)
        if 0 < len(g) - 1 < deg:
            q = [0] * (deg - (len(g) - 1) + 1)
            rem = list(poly)
            dg = len(g) - 1
            while len(rem) - 1 >= dg and any(rem):
                coef = rem[-1]
                sh = len(rem) - 1 - dg
                q[sh] = coef
                for i, c in enumerate(g):
                    if c:
                        rem[sh + i] ^= f.mul(coef, c)
                _gf_poly_trim(rem)
            return _gf_poly_split_roots(f, g) + _gf_poly_split_roots(f, q)
    raise ArithmeticError("failed to split polynomial over F_{2^n}")


def _egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = _egcd(b, a % b)
    return g, y, x - (a // b) * y


def dobbertin_exceptional_betas(field, a, d):
    """Deterministically compute E_a = {0} union {beta in F_{2^n}* : beta^d = a} (|E_a| <= 4)."""
    n = field.degree
    old.check_word(a, n)
    if not a:
        raise ValueError("expected nonzero component a")
    N_minus_1 = (1 << n) - 1
    g, u, _ = _egcd(d, N_minus_1)
    u %= N_minus_1
    r = field.pow(a, u)
    betas = [0]
    if g == 1:
        if field.pow(r, d) == a:
            betas.append(r)
    elif g == 3:
        if field.pow(r, N_minus_1 // 3) == 1:
            roots = _gf_poly_split_roots(field, [r, 0, 0, 1])
            for beta in sorted(set(roots)):
                if beta and field.pow(beta, d) == a:
                    betas.append(beta)
    else:
        raise ArithmeticError(f"unexpected Dobbertin gcd(d, 2^n - 1) = {g}")
    return betas


def _uniform_below(limit, getbits):
    """Exact fair-bit uniform integer in [0, limit)."""
    if type(limit) is not int or limit < 1:
        raise ValueError("limit must be a positive integer")
    width = (limit - 1).bit_length()
    while True:
        v = getbits(width)
        if v < limit:
            return v


class FoldedPower:
    """Exact signed Welch / Niho1 / Niho2 / Dobbertin evaluator and exact Born sampler.

    threads sets the worker count for signed and support queries. The default
    comes from FOLDED_CARRIES_THREADS, or one when unset.

    For Welch, uses the exact 2-term mod-4 sign formula (halving 2-adic guard precision to
    L = 2 + v_2((h+2)!)) and an optional zero-slack 1-bit J = h+1 Born sampler.
    For Dobbertin, isolates the <= 4 exceptional frequencies E_a = {0} U {beta : beta^d = a}
    and performs exact disjoint-mixture rejection sampling in <= 5 expected proposals.
    """

    def __init__(self, modulus, a, family, *, native=True, welch_mod4=True, threads=None):
        self.field = f = Field(modulus)
        self.n = n = f.degree
        old.check_word(a, n)
        if not a:
            raise ValueError("expected nonzero component")
        if family == "Welch" and n % 2 and n >= 5:
            h, delta, s = n // 2, 1, (3, 1)
        elif family == "Niho1" and n % 4 == 1 and n >= 5:
            h, delta, s = n // 4, 1, (-1, 1, 1, 0)
        elif family == "Niho2" and n % 4 == 3 and n >= 7:
            h, delta, s = n // 4, 3, (-1, 0, 2, 4)
        elif family == "Dobbertin" and n % 5 == 0:
            h, delta, s = n // 5, 0, (-1, 1, 1, 1, 1)
        else:
            raise ValueError("field degree outside the requested exponent family")
        self.threads = _thread_count(threads)
        self.h, self.delta, self.stencil = h, delta, s
        self.d = sum(v << (j * h) for j, v in enumerate(s))
        self.family, self.a, self._native = family, a, native
        self.dual = old.trace_coordinates(f)
        self.welch_mod4 = family == "Welch" and welch_mod4
        self._support_engine = None
        self._dobbertin_exc = None

        if self.welch_mod4:
            # Hollmann-Xiang carry floor kills M_1 = ... = M_h = 0 identically;
            # 2-term mod-4 formula needs only J = h + 2 and L = 2 + v_2((h+2)!).
            J = h + 2
            self._v1 = (h + 1) - (h + 1).bit_count()
            self._v2 = (h + 2) - (h + 2).bit_count()
            # Every odd residue is its own inverse modulo four.
            self._u1_inv = 1
            for j in range(1, h + 2):
                self._u1_inv = (self._u1_inv * (j // (j & -j))) & 3
            self._c_h2 = comb(h + 2, 2)
            ring_bits = 2 + self._v2
            self.engine = FoldedCarryEngine(
                f,
                h,
                delta,
                [s, (1,) + (0,) * (len(s) - 1)],
                2,
                bound=(1 << (h + 1)) + 1,
                limit=J,
                ring_bits=ring_bits,
                native=native, threads=self.threads,
            )
        else:
            if family == "Dobbertin":
                # Kolsch (2026) Theorem 2.2 global bound: |W_n(a, beta)| <= q^2(q + 1).
                bound = (1 << (3 * h)) + (1 << (2 * h)) + 1
            else:
                bound = (1 << ((n + 1) // 2)) + 1
            self.engine = FoldedCarryEngine(
                f, h, delta, [s, (1,) + (0,) * (len(s) - 1)], 2, bound, native=native, threads=self.threads
            )
        self.engine.warm_conjugates(a)

    def set_threads(self, threads):
        """Set the worker count for this model and its support engine."""
        self.threads = _thread_count(threads)
        self.engine.set_threads(self.threads)
        if self._support_engine is not None:
            self._support_engine.set_threads(self.threads)

    def _welch_from_moments(self, moments):
        h = self.h
        m1, m2 = moments[h + 1], moments[h + 2]
        mask = self.engine.ring.mask
        if m1 & ((1 << self._v1) - 1):
            raise ArithmeticError("nonintegral Welch (h+1)-binomial moment")
        r1 = ((m1 >> self._v1) * self._u1_inv) & 3
        num2 = (m2 - self._c_h2 * m1) & mask
        if num2 & ((1 << self._v2) - 1):
            raise ArithmeticError("nonintegral Welch (h+2)-binomial moment")
        r2 = (num2 >> self._v2) & 1
        q = (r1 + 2 * r2) & 3
        if (h + 1) & 1:
            q = (-q) & 3
        if q == 0:
            return 0
        if q == 1:
            return 1 << (h + 1)
        if q == 3:
            return -(1 << (h + 1))
        raise ArithmeticError("Welch value fell outside {0, +-2^{(n+1)/2}}")

    def walsh(self, y):
        """Return the exact signed Walsh integer W_n(a, y)."""
        old.check_word(y, self.n)
        beta = matvec(self.dual, y)
        if self.welch_mod4:
            return self._welch_from_moments(self.engine.moments([self.a, beta]))
        return 1 + self.engine.character([self.a, beta]).c[0]

    def walsh_pair(self, a_override, beta):
        """Evaluate W_n(a_override, beta) directly in field trace coordinates."""
        old.check_word(a_override, self.n)
        old.check_word(beta, self.n)
        if not a_override:
            return (1 << self.n) if beta == 0 else 0
        if self.welch_mod4:
            return self._welch_from_moments(self.engine.moments([a_override, beta]))
        return 1 + self.engine.character([a_override, beta]).c[0]

    def support_engine(self):
        """Return (building lazily) the zero-slack 1-bit J = h+1 Welch support engine."""
        if self.family != "Welch":
            raise ValueError("zero-slack support engine is defined for Welch")
        if self._support_engine is None:
            h = self.h
            v1 = (h + 1) - (h + 1).bit_count()
            eng = FoldedCarryEngine(
                self.field,
                h,
                1,
                [self.stencil, (1, 0)],
                2,
                bound=(1 << (h + 1)) + 1,
                limit=h + 1,
                ring_bits=1 + v1,
                native=self._native, threads=self.threads,
            )
            eng.warm_conjugates(self.a, source=self.engine)
            self._support_engine = eng
        return self._support_engine

    def support_nonzero(self, y):
        """Exact 1-bit test of W_n(a, y) != 0 using the zero-slack J = h+1 Welch graph."""
        old.check_word(y, self.n)
        beta = matvec(self.dual, y)
        eng = self.support_engine()
        h = self.h
        v1 = (h + 1) - (h + 1).bit_count()
        m1 = eng.moments([self.a, beta])[h + 1]
        if m1 & ((1 << v1) - 1):
            raise ArithmeticError("nonintegral zero-slack Welch moment")
        return bool((m1 >> v1) & 1)

    def _init_dobbertin_exceptional(self):
        if self._dobbertin_exc is None:
            betas = dobbertin_exceptional_betas(self.field, self.a, self.d)
            exc_items = []
            exc_set = set()
            total_exc_sq = 0
            for beta in betas:
                y = physical_mask(self.field, beta)
                w = self.walsh(y)
                w2 = w * w
                exc_items.append((y, w, w2))
                exc_set.add(y)
                total_exc_sq += w2
            self._dobbertin_exc = (exc_items, exc_set, total_exc_sq)
        return self._dobbertin_exc

    def dobbertin_exceptional_table(self):
        """Return the cached list of (y_phys, W_n(a, y), W^2) for E_a (|E_a| <= 4)."""
        if self.family != "Dobbertin":
            raise ValueError("exceptional table is defined for Dobbertin")
        return list(self._init_dobbertin_exceptional()[0])

    def amplitude(self, y):
        return Fraction(self.walsh(y), 1 << self.n)

    def probability(self, y):
        return self.amplitude(y) ** 2

    def sample(self, getbits=randbits, *, zero_slack=False):
        if self.family == "Dobbertin":
            exc_items, exc_set, m_exc = self._init_dobbertin_exceptional()
            N = 1 << self.n
            m_reg = 4 * N * N
            m_tot = m_reg + m_exc
            while True:
                u = _uniform_below(m_tot, getbits)
                if u < m_exc:
                    acc = 0
                    for y, _, w2 in exc_items:
                        acc += w2
                        if u < acc:
                            return y
                else:
                    y = getbits(self.n)
                    if y in exc_set:
                        continue
                    w = self.walsh(y)
                    w2 = w * w
                    if w2 > 4 * N:
                        raise ArithmeticError(
                            f"Dobbertin regular coefficient {w} exceeded Hasse bound 2*sqrt(N)"
                        )
                    if getbits(self.n + 2) < w2:
                        return y
        if self.family == "Welch" and zero_slack:
            while True:
                y = getbits(self.n)
                if self.support_nonzero(y):
                    return y
        while True:
            y = getbits(self.n)
            if self.walsh(y):
                return y

    def sample_tv(self, bits_precision, getbits=randbits, *, zero_slack=False):
        """Bounded-call fair-bit Born sampler with certified total variation distance <= 2^{-bits_precision}.

        For Dobbertin, pads the exact integer ticket total m_tot <= 5 N^2 to the next power of 2
        (<= 8 N^2), so each bounded-cost raw draw succeeds with exact probability N^2 / 2^width >= 1/8
        and 6 * bits_precision attempts guarantee failure probability <= (7/8)^{6B} < 2^{-B}.
        For Welch and Niho (exact AB support of size 2^{n-1}), each draw succeeds with probability 1/2,
        so bits_precision attempts guarantee failure probability = 2^{-B}.
        """
        if type(bits_precision) is not int or bits_precision < 1:
            raise ValueError("bits_precision must be a positive integer")
        if self.family == "Dobbertin":
            exc_items, exc_set, m_exc = self._init_dobbertin_exceptional()
            N = 1 << self.n
            m_tot = 4 * N * N + m_exc
            width = (m_tot - 1).bit_length()
            for _ in range(6 * bits_precision):
                u = getbits(width)
                if u >= m_tot:
                    continue
                if u < m_exc:
                    acc = 0
                    for y, _, w2 in exc_items:
                        acc += w2
                        if u < acc:
                            return y
                else:
                    y = getbits(self.n)
                    if y in exc_set:
                        continue
                    w = self.walsh(y)
                    w2 = w * w
                    if w2 > 4 * N:
                        raise ArithmeticError(
                            f"Dobbertin regular coefficient {w} exceeded Hasse bound 2*sqrt(N)"
                        )
                    if getbits(self.n + 2) < w2:
                        return y
            return 0
        for _ in range(bits_precision):
            y = getbits(self.n)
            if (self.family == "Welch" and zero_slack and self.support_nonzero(y)) or (
                not (self.family == "Welch" and zero_slack) and self.walsh(y)
            ):
                return y
        return 0


class FastTeich(old.TeichFourier):
    """Optimized order-2/4/8 Teichmuller evaluator and exact cyclotomic sampler."""

    def __init__(self, modulus, a, d=1, order=8, b=0, *, native=True):
        super().__init__(modulus, a, d, order, b)
        envelope = d * order // 2 - 1
        bound = min((1 << self.n) - 1, isqrt(envelope**2 << self.n) + 1)
        self.engine = FoldedCarryEngine(
            self.field, self.n, 0, [(d,), (1,), (1,)], order, bound, native=native
        )
        self.engine.warm_conjugates(a)

    def amplitude(self, word):
        old.check_word(word, self.n)
        y = matvec(self.dual, word)
        if self.d == 1 and self.order == 2:
            return ONE if y == self.a else ZERO
        torus = self.engine.character([self.a, self.b, y], [1, 1, self.order // 2])
        return (ONE + torus).scale(Fraction(1, 1 << self.n))


class FastLaurent(old.CurveCenter):
    """Optimized Laurent-coupled trilinear field center evaluator and sampler."""

    def __init__(self, modulus, a, d, rank=1, *, native=True):
        super().__init__(modulus, a, d, rank)
        bound = min((1 << self.n) - 1, isqrt((d + 1) ** 2 << self.n) + 1)
        self.engine = FoldedCarryEngine(
            self.field, self.n, 0, [(d,), (1,), (-1,)], bound=bound, native=native
        )
        self.engine.warm_conjugates(a)

    def coefficient(self, y, u, v, c):
        if not c and self.pure:
            torus = self.pure.walsh(y) - 1
        else:
            torus = self.engine.character([self.a, matvec(self.dual, y), c]).c[0]
        return torus + ((1 << self.m) if not (u or v) else 0)
