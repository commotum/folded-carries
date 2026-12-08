"""Exact physical-word Fourier samplers and certified binary coordinate recovery.

Little-endian words. Raw diagonal records toggle monomials. An ANF is a support,
with the empty monomial (mask zero) denoting a constant one.
"""
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_, xor
from secrets import randbits
from typing import Protocol

from . import samplers as cs
from .field_fourier import FieldFourier, module_basis, orbit
from .finite_field import (
    BinaryField,
    echelon,
    inverse,
    kernel,
    matvec,
    one_irreducible_factor,
    slices,
    transpose,
)

Cyclo, ZERO, ONE, ROOT = cs.Cyclo, cs.ZERO, cs.ONE, cs.ROOT
Span, bits = cs.Span, cs.bits
_INV_SQRT2 = (ROOT[1] - ROOT[3]).scale(Fraction(1, 2))
_DIAG = {"Z": 1, "CZ": 2, "CCZ": 3}
_MARK = {**_DIAG, "S": 1, "T": 1, "Td": 1}
_SUFFIX = {**_MARK, "X": 1, "CX": 2, "CCX": 3, "H": 1}
_POWERS = {"Z": 4, "CZ": 4, "CCZ": 4, "S": 2, "T": 1, "Td": -1}
_EXPONENTS = (3, 7, 11, 13)


def _positive(x, name):
    if type(x) is not int or x < 1:
        raise ValueError(f"{name} must be a positive integer")
    return x


def _word(x, width):
    if type(x) is not int or x < 0 or x.bit_length() > width:
        raise ValueError("word outside the physical register")
    return x


def _gate(width, record, allowed):
    if not isinstance(record, (tuple, list)) or not record:
        raise ValueError("expected a named gate tuple")
    name, *wires = record
    if (type(name) is not str or allowed.get(name) != len(wires)
            or any(type(i) is not int or not 0 <= i < width for i in wires)
            or len(set(wires)) != len(wires)):
        raise ValueError(f"invalid gate {record!r} on {width} wires")
    return (name, *wires)


def _mask(wires):
    return sum(1 << i for i in wires)


def _axes(w):
    return tuple(1 << i for i in range(w))


def _records(gates):
    if isinstance(gates, (ANF, set, frozenset, str, bytes)):
        raise ValueError("raw input must be a multiset sequence of gate records")
    try:
        return iter(gates)
    except TypeError as exc:
        raise ValueError("expected iterable gate records") from exc


@dataclass(frozen=True)
class ANF:
    width: int
    terms: frozenset

    def __post_init__(self):
        _positive(self.width, "width")
        if not isinstance(self.terms, (set, frozenset)):
            raise ValueError("ANF requires a set of distinct monomial masks")
        if any(_word(t, self.width).bit_count() > 3 for t in self.terms):
            raise ValueError("expected a Boolean polynomial of degree at most three")
        object.__setattr__(self, "terms", frozenset(self.terms))

    @classmethod
    def from_gates(cls, width, gates):
        _positive(width, "width")
        terms = set()
        for record in _records(gates):
            terms.symmetric_difference_update([_mask(_gate(width, record, _DIAG)[1:])])
        return cls(width, terms)

    def __call__(self, x):
        _word(x, self.width)
        return sum(x & t == t for t in self.terms) % 2


def _points(w, degree):
    for k in range(degree + 1):
        yield from (_mask(ix) for ix in combinations(range(w), k))


def _expand(w, phase):
    # Triangular Boolean interpolation, including the constant coefficient.
    coeff = set()
    for x in _points(w, 3):
        value = phase(x)
        sub = x
        while sub:
            sub = (sub - 1) & x
            value ^= sub in coeff
        if value:
            coeff.add(x)
    return frozenset(coeff)


def _groups(groups, width):
    try:
        z, l, r = (tuple(g) for g in groups)
    except (ValueError, TypeError) as exc:
        raise ValueError("expected three groups of wire indices") from exc
    wires = z + l + r
    if (any(type(i) is not int for i in wires) or sorted(wires) != list(range(width))
            or not z or not l or len(l) != len(r) or len(l) % len(z)):
        raise ValueError("invalid field layout")
    return z, l, r


def _exponents(values):
    try:
        values = tuple(values)
    except TypeError as exc:
        raise ValueError("expected center exponents") from exc
    if not values or any(type(d) is not int or d not in _EXPONENTS for d in values):
        raise ValueError("unsupported center exponent")
    return values


class IslandBase(Protocol):
    width: int
    bound: int  # uniform conditional expected remaining random-word calls
    def amplitude(self, word) -> Cyclo: ...
    def sample(self, getbits=randbits) -> int: ...


class _Sampling:
    def probability(self, word):
        return self.amplitude(word).norm2()

    def sample_tv(self, B, getbits=randbits):
        gb = _checked(getbits)
        budget = 2 * self.bound * _positive(B, "TV bits")

        class Cutoff(Exception):
            pass

        def capped(k):
            nonlocal budget
            if not budget:
                raise Cutoff
            budget -= 1
            return gb(k)
        try:
            return self.sample(capped)
        except Cutoff:
            return 0


def _checked(getbits):
    if not callable(getbits):
        raise ValueError("expected a fair-word source")
    def draw(k):
        return _word(getbits(k), k)
    return draw


class AdaptedIsland(_Sampling):
    """Uniform exact interface to a constructed Goal 44/48 arithmetic model."""
    def __init__(self, model):
        self.model = model
        if isinstance(model, FieldFourier):
            n, m = model.field.degree, model.rank * model.field.degree
            self.width, self.bound = n + 2*m, 21
            self._draw = lambda gb: cs.MultiCenter._draw_core(model, n, m, gb)
            self._amp = lambda y: Fraction(model.signed_word(y), 1 << (n+m))
            return
        if isinstance(model, cs.RecognizedCurve):
            c = model.curve
            self.width, self.bound = c.n+2*c.m, 5+8*(c.d+1)**2
        elif isinstance(model, cs.CurveCenter):
            self.width, self.bound = model.n+2*model.m, 5+8*(model.d+1)**2
        elif isinstance(model, cs.MultiCenter):
            self.width, self.bound = model.width, 46+42*len(model.bridge)
        elif isinstance(model, cs.TeichFourier):
            k = 2 if model.welch else max(1, (model.d*model.order//2-1)**2)
            self.width, self.bound = model.n, 3*(1+k)
        elif isinstance(model, cs.PowerWalsh):
            self.width, self.bound = model.n, 15
        elif isinstance(model, cs.RingQuadratic):
            self.width, self.bound = 2*model.n, 1
        elif isinstance(model, cs.SCode):
            self.width, self.bound = model.width, 1
        elif isinstance(model, cs.DualCode):
            self.width = model.width
            self.bound = 2*(len(model.local)+1)*(len(model.dual)+1)
        elif isinstance(model, cs.SquareCode):
            self.width, self.bound = model.n, 5*(1+len(model.shifts)**2)
        else:
            raise ValueError("unknown arithmetic model")
        self._draw, self._amp = model.sample, model.amplitude

    def amplitude(self, word):
        v = self._amp(_word(word, self.width))
        return v if isinstance(v, Cyclo) else ONE.scale(v)

    def sample(self, getbits=randbits):
        return _word(self._draw(_checked(getbits)), self.width)


def _field_inputs(core, x):
    """Original input -> primal field coordinates, blockwise via trace duality."""
    n = core.field.degree
    dual = cs.trace_coordinates(core.field)
    return tuple(matvec(dual, cs.characters(forms[i:i+n], x))
                 for forms in core.output_maps for i in range(0, len(forms), n))


def _pure_value(f, coords):
    r = (len(coords)-1)//2
    inner = reduce(xor, (f.mul(u, v) for u, v in zip(coords[1:1+r], coords[1+r:])), 0)
    return f.trace(f.mul(coords[0], inner))


def _core_input_map(core):
    n = core.field.degree
    return tuple(sum(c << (n*i) for i,c in enumerate(_field_inputs(core,x)))
                 for x in _axes(len(core.inverse_map)))


def _pure_evaluator(core):
    cols = _core_input_map(core)
    n, f = core.field.degree, core.field
    mask = (1 << n)-1
    def evaluate(x):
        v = matvec(cols, x)
        return _pure_value(f, [(v >> i) & mask for i in range(0, len(cols), n)])
    return evaluate


def power_island(modulus, a, exponent=13):
    f = BinaryField(modulus)
    _word(a, f.degree)
    if type(exponent) is not int:
        raise ValueError("expected an integer exponent")
    return AdaptedIsland(cs.PowerWalsh(modulus, a, exponent))


def teich_island(modulus, a, d=3, order=8, b=0, *, welch=False):
    f = BinaryField(modulus)
    _word(a, f.degree)
    _word(b, f.degree)
    if type(d) is not int or type(order) is not int or type(welch) is not bool:
        raise ValueError("invalid Teichmueller parameters")
    return AdaptedIsland(cs.TeichFourier(modulus, a, d, order, b, welch=welch))


class _LaurentCenter(cs.CurveCenter):
    """Reuse a punctured character sum across leaf pairs with the same product."""
    def __init__(self, modulus, a, d, rank):
        super().__init__(modulus, a, d, rank)
        width = self.n + 2*self.m

        @lru_cache(maxsize=2*width**2)
        def torus(y, product):
            if product == 0 and self.pure is not None:
                return self.pure.walsh(y)-1
            gamma = matvec(self.dual,y)
            terms = [(d,a,1),(1,gamma,1),(-1,product,1)]
            return cs._trace_character(self.field,terms).c[0]
        self._torus = torus

    def coefficient(self, y, u, v, c):
        return self._torus(y,c) + ((1 << self.m) if not (u or v) else 0)


def laurent_island(modulus, a, d, rank=1):
    _word(a, BinaryField(modulus).degree)
    _positive(rank, "rank")
    _exponents((d,))
    return AdaptedIsland(_LaurentCenter(modulus, a, d, rank))


def ring_island(modulus, a, b, basis=None):
    n = BinaryField(modulus).degree
    _word(a,n)
    _word(b,n)
    if basis is not None:
        basis = tuple(_word(e,n) for e in basis)
        if len(basis) != n or len(echelon(basis)) != n:
            raise ValueError("expected a full binary digit basis")
    return AdaptedIsland(cs.RingQuadratic(modulus,a,b,basis))


def code_island(kind, width, rows):
    _positive(width, "width")
    if kind == "square":
        rows = tuple(_word(v,width) for v in rows)
        if len(rows) != width:
            raise ValueError("expected a square binary matrix")
        return AdaptedIsland(cs.SquareCode(rows))
    if kind not in ("S", "dual"):
        raise ValueError("unknown parity-code family")
    gates = []
    for row in _records(rows):
        if not isinstance(row,(tuple,list)) or len(row) != 2 or type(row[1]) is not int:
            raise ValueError("expected a parity mask and an integer coefficient")
        gates.append((_word(row[0],width),row[1]))
    cls = cs.DualCode if kind == "dual" else cs.SCode
    return AdaptedIsland(cls(width,gates))


def recognize_single_center(width, raw_gates, groups, exponents=_EXPONENTS):
    """Supplied physical partition. Accept a pure core or a whitelisted twist."""
    return _recognize_single(ANF.from_gates(width,raw_gates), groups, _exponents(exponents), True)


class RecognizedCurve(AdaptedIsland):
    @classmethod
    def recognize(cls, n, m, gates, exponents=_EXPONENTS):
        _positive(n, "center width")
        _positive(m, "leaf width")
        if m % n:
            raise ValueError("leaf width must be divisible by center degree")
        ds = _exponents(exponents)
        w = n+2*m
        anf = ANF.from_gates(w, gates)
        return _recognize_single(anf, (range(n), range(n,n+m), range(n+m,w)), ds, False)


def _recognize_single(anf, groups, ds, allow_pure):
    center, left, right = _groups(groups, anf.width)
    cmask = _mask(center)
    cross = {t for t in anf.terms if t & ~cmask}
    if any(t.bit_count() != 3 for t in cross):
        return None
    core = FieldFourier.from_phase(anf.width, cross, (center, left, right))
    if core is None:
        return None
    center_terms = anf.terms - cross
    pure = _pure_evaluator(core)
    if allow_pure and not center_terms:
        if _expand(anf.width, pure) == anf.terms:
            return AdaptedIsland(core)
        return None
    f, n = core.field, len(center)
    lookup = _core_input_map(core)
    mask = (1 << n)-1
    points = [matvec([1 << i for i in center], t) for t in _points(n, 3)]
    targets = [sum(x & t == t for t in center_terms) % 2 for x in points]
    target = sum(b << i for i, b in enumerate(targets))
    for d in ds:
        powers = [f.pow(matvec(lookup, x) & mask, d) for x in points]
        span = Span(sum(f.trace(f.mul(a, v)) << i for i,v in enumerate(powers))
                    for a in _axes(n))
        rem, a = span.reduce(target)
        if rem or (not a and not span.kernel):
            continue
        a = a or span.kernel[0]
        if any(f.trace(f.mul(a,v)) != b for v,b in zip(powers,targets)):
            continue
        def phase(x):
            z = matvec(lookup, x) & mask
            return pure(x) ^ f.trace(f.mul(a, f.pow(z, d)))
        if _expand(anf.width, phase) == anf.terms:
            curve = _LaurentCenter(core.modulus, a, d, core.rank)
            model = cs.RecognizedCurve(core, curve, inverse(cs.trace_coordinates(f)))
            reader = RecognizedCurve(model)
            reader.coefficient_witness = a
            reader.exponent = d
            return reader
    return None


def recognize_circuit(initial, operations, groups=None):
    """Literal signed amplitudes for a pure-core H/diagonal/H preparation."""
    if type(initial) is not str or not initial or set(initial)-{"0","1"}:
        raise ValueError("expected initial bits in increasing wire order")
    w = len(initial)
    layout = _groups(groups, w) if groups is not None else None
    depth = [0]*w
    initial_word = sum((c == "1") << i for i,c in enumerate(initial))
    middle = {1 << i for i in bits(initial_word)}
    final = set()
    gates = [_gate(w, record, {**_DIAG, "H": 1}) for record in _records(operations)]
    sign = 0
    for name, *wires in gates:
        d = depth[wires[0]]
        if name == "H":
            depth[wires[0]] += 1
        elif any(depth[i] != d for i in wires):
            return None
        else:
            mask = _mask(wires)
            if d == 0:
                sign ^= int(initial_word & mask == mask)
            elif d in (1,2):
                (middle if d == 1 else final).symmetric_difference_update([mask])
    if depth != [2]*w:
        return None
    layouts = [layout] if layout else ((range(n), range(n,(w+n)//2), range((w+n)//2,w))
              for n in range(1,w//3+1) if (w-n) % (2*n) == 0)
    for layout in layouts:
        core = FieldFourier.from_phase(w, middle, layout)
        if core:
            core.phase_bit ^= sign
            pure = _pure_evaluator(core)
            def certified_phase(x):
                return pure(x ^ core.origin) ^ cs.parity(core.linear & x) ^ core.phase_bit
            if _expand(w, certified_phase) != middle ^ ({0} if sign else set()):
                continue
            core.final_phase = tuple(final)
            return AdaptedIsland(core)
    return None


@dataclass(frozen=True)
class ReversiblePermutation:
    """Efficient bijection and inverse, optionally with a unit phase on the input word."""
    forward: object
    inverse: object
    phase: object = None

    def __post_init__(self):
        if not callable(self.forward) or not callable(self.inverse):
            raise ValueError("a permutation needs callable forward and inverse maps")
        if self.phase is not None and not callable(self.phase):
            raise ValueError("expected a monomial phase function")


def _ops(word, operations, width, backward=False):
    angle, custom = 0, ONE
    for op in operations:
        if isinstance(op, ReversiblePermutation):
            fn = op.inverse if backward else op.forward
            target = _word(fn(word), width)
            undo = op.forward if backward else op.inverse
            if _word(undo(target),width) != word:
                raise ValueError("supplied maps fail the inverse identity")
            if op.phase is not None:
                value = op.phase(target if backward else word)
                if (not isinstance(value, Cyclo) or len(value.c) != 4
                        or not all(isinstance(c,(int,Fraction)) for c in value.c)
                        or value.norm2() != ONE):
                    raise ValueError("expected a unit phase in Q(zeta_8)")
                custom = custom * value
            word = target
        else:
            name, *ix = op
            if name in ("X","CX","CCX"):
                if all(word >> i & 1 for i in ix[:-1]):
                    word ^= 1 << ix[-1]
            elif all(word >> i & 1 for i in ix):
                angle += _POWERS[name]
    phase = ROOT[angle % 8]
    return word, phase if custom == ONE else custom*phase


def _characters(gate):
    name, *ix = gate
    size = 1 << len(ix)
    delta = ROOT[_POWERS[name] % 8] - ONE
    for subset in range(size):
        shift = _mask(ix[j] for j in bits(subset))
        coeff = delta.scale(Fraction((-1)**subset.bit_count(), size))
        if not subset:
            coeff = coeff + ONE
        if coeff != ZERO:
            yield coeff, shift


@dataclass(frozen=True)
class _Path:
    coeff: Cyclo
    shift: int
    ops: tuple
    weight: Cyclo


class PerturbedIsland(_Sampling):
    def __init__(self, base: IslandBase, extra_in_layer_gates, suffix_gates):
        marks = tuple(_records(extra_in_layer_gates))
        suffix = tuple(_records(suffix_gates))
        if isinstance(base, PerturbedIsland):
            marks = base._marks + marks
            suffix = base._suffix + suffix
            base = base.base
        if isinstance(base, AdaptedIsland) and isinstance(base.model, FieldFourier) and base.model.final_phase:
            core = base.model
            final = tuple((("Z","CZ","CCZ")[m.bit_count()-1], *bits(m)) for m in core.final_phase)
            suffix = final + suffix
            base = AdaptedIsland(replace(core, final_phase=()))
        self._marks, self._suffix = marks, suffix
        self.base = base
        self.width = _positive(getattr(base,"width",None), "base width")
        _positive(getattr(base,"bound",None), "base remaining-call bound")
        if not callable(getattr(base,"amplitude",None)) or not callable(getattr(base,"sample",None)):
            raise ValueError("invalid island interface")
        paths = [(ONE, 0, ())]
        for record in marks:
            chars = list(_characters(_gate(self.width, record, _MARK)))
            paths = [(b*c, s^t, ops) for b,s,ops in paths for c,t in chars]
        for record in suffix:
            op = record if isinstance(record, ReversiblePermutation) else _gate(self.width, record, _SUFFIX)
            if isinstance(op, tuple) and op[0] == "H":
                paths = [(b*_INV_SQRT2, s, ops+((name, op[1]),))
                         for b,s,ops in paths for name in ("X", "Z")]
            else:
                paths = [(b,s,ops+(op,)) for b,s,ops in paths]
        self.paths = tuple(_Path(b,s,ops,b.norm2()) for b,s,ops in paths)
        self.M = len(paths)
        self.bound = (2*(self.M-1) + base.bound + 2)*(1+self.M)

    def _terms(self, y):
        _word(y, self.width)
        # At most M entries per query, even for a huge physical register.
        cache = {}
        for p in self.paths:
            x, phase = _ops(y, reversed(p.ops), self.width, True)
            x ^= p.shift
            if x not in cache:
                cache[x] = self.base.amplitude(x)
            yield (p.coeff*phase)*cache[x]

    def amplitude(self, word):
        return sum(self._terms(word), ZERO)

    def proposal_law(self, word):
        """Return coherent amplitude and UNscaled proposal probability Q(y)."""
        values = list(self._terms(word))
        return sum(values, ZERO), sum((v.norm2() for v in values), ZERO)

    def rejection_weights(self, word):
        """Exact acceptance numerator and denominator; both zero off proposal support."""
        amp, q = self.proposal_law(word)
        return amp.norm2(), q.scale(self.M)

    def _proposal(self, gb):
        left = ONE
        for p in self.paths:
            if cs.coin(p.weight, left, gb):
                break
            left = left - p.weight
        x = _word(self.base.sample(gb), self.width) ^ p.shift
        return _ops(x, p.ops, self.width)[0]

    def sample(self, getbits=randbits):
        gb = _checked(getbits)
        while True:
            y = self._proposal(gb)
            numerator, denominator = self.rejection_weights(y)
            if denominator != ZERO and cs.coin(numerator, denominator, gb):
                return y


def _components(vertices, edges):
    adj = {i: set() for i in vertices}
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    colors = {}
    for start in adj:
        if start in colors:
            continue
        if not adj[start]:
            return None
        colors[start] = 0
        stack = [start]
        while stack:
            i = stack.pop()
            for j in adj[i]:
                if j not in colors:
                    colors[j] = 1 ^ colors[i]
                    stack.append(j)
                elif colors[j] == colors[i]:
                    return None
    return tuple(tuple(sorted(i for i in colors if colors[i] == c)) for c in (0,1))


def _quotients(tensor):
    """All two-anchor intersections, canonicalized before four-anchor joins."""
    planes = [tuple(echelon(row).values()) for row in tensor]
    seen = set()
    for a,b in combinations(planes, 2):
        if not a or len(a) != len(b) or len(a) % 2:
            continue
        span = Span(a+b)
        n = len(a)//2
        if len(span.kernel) != n:
            continue
        rows = [matvec(a, k & ((1 << len(a))-1)) for k in span.kernel]
        pivots = echelon(rows)
        for i in sorted(pivots):
            for j in pivots:
                if j > i and pivots[j] >> i & 1:
                    pivots[j] ^= pivots[i]
        key = tuple(v for _,v in sorted(pivots.items()))
        if key not in seen:
            seen.add(key)
            yield key


def _classify(anf, quotients):
    nc = sum(map(len, quotients))
    all_rows = sum(quotients, ())
    cmask = reduce(or_, all_rows, 0)
    if cmask.bit_count() != nc or len(echelon(all_rows)) != nc:
        return None
    edges = {}
    for t in anf.terms:
        l = t & ~cmask
        if not l:
            continue
        c = t & cmask
        if l.bit_count() != 2 or c.bit_count() != 1:
            return None
        edges[l] = edges.get(l, 0) ^ c
    spans = [Span(q) for q in quotients]
    blocks = [[] for _ in spans]
    for edge, v in edges.items():
        owners = [i for i,s in enumerate(spans) if s.reduce(v)[0] == 0]
        if len(owners) != 1:
            return None
        blocks[owners[0]].append(tuple(bits(edge)))
    groups = [tuple(bits(cmask))]
    used = set(groups[0])
    for q, block in zip(quotients, blocks):
        vertices = {v for edge in block for v in edge}
        if used & vertices or not vertices:
            return None
        used.update(vertices)
        sides = _components(vertices, block)
        if not sides or len(sides[0]) != len(sides[1]) or len(sides[0]) % len(q):
            return None
        groups.extend(sides)
    return tuple(groups) if len(used) == anf.width else None


def _pure_partition(tensor):
    w = len(tensor)
    ranks = [len(echelon(row)) for row in tensor]
    values = sorted(set(ranks))
    if len(values) == 2:
        n = ranks.count(values[1])
        if values != [2*n,w-n] or (w-n) % (2*n):
            return None
        zs = tuple(i for i in range(w) if ranks[i] == values[1])
        leaves = [i for i in range(w) if i not in zs]
        sides = _components(leaves, ((i,j) for i,j in combinations(leaves,2) if tensor[i][j]))
        if sides and len(sides[0]) == len(sides[1]):
            return (zs, *sides)
    elif len(values) == 1 and w % 3 == 0 and values[0] == 2*w//3:
        groups = {tuple(j for j in range(w) if not tensor[i][j]) for i in range(w)}
        if len(groups) == 3 and all(len(g) == w//3 for g in groups):
            ordered = tuple(sorted(groups))
            if len(set(sum(ordered, ()))) == w:
                return ordered
    return None


def _to_anf(width, raw_gates_or_anf):
    _positive(width, "width")
    anf = raw_gates_or_anf if isinstance(raw_gates_or_anf, ANF) else ANF.from_gates(width, raw_gates_or_anf)
    if anf.width != width:
        raise ValueError("ANF width differs from requested width")
    return anf


def recover_permuted_single_center(width, raw_gates_or_anf, exponents=_EXPONENTS):
    return _permuted_single(width, raw_gates_or_anf, exponents, True)


def recover_permuted_curve(width, raw_gates_or_anf, exponents=_EXPONENTS):
    """Require a certified nonzero coefficient witness even on a pure trace function."""
    return _permuted_single(width, raw_gates_or_anf, exponents, False)


def _permuted_single(width, raw_gates_or_anf, exponents, allow_pure):
    ds = _exponents(exponents)
    anf = _to_anf(width, raw_gates_or_anf)
    tensor = slices((t for t in anf.terms if t.bit_count() == 3), width)
    groups = _pure_partition(tensor)
    if groups:
        reader = _recognize_single(anf, groups, ds, allow_pure)
        if reader:
            return reader
    for quotient in _quotients(tensor):
        groups = _classify(anf, (quotient,))
        if groups:
            reader = _recognize_single(anf, groups, ds, allow_pure)
            if reader:
                return reader
    return None


class _PhysicalIsland(_Sampling):
    """Given old inputs x_old=M x_phys, pull/push Fourier labels by transposes."""
    def __init__(self, base, matrix):
        self.base = base
        self.width, self.bound = base.width, base.bound
        self.matrix = tuple(matrix)
        self._push = transpose(matrix, self.width)
        self._pull = inverse(self._push)

    def amplitude(self, word):
        return self.base.amplitude(matvec(self._pull, _word(word, self.width)))

    def sample(self, getbits=randbits):
        return matvec(self._push, self.base.sample(getbits))


def _multi_value(model):
    evaluators = [_pure_evaluator(c[0]) for c in model.cores]
    def evaluate(x):
        bridge_sign = sum(b * (-1)**((t & x).bit_count() % 2) for t,b in model.bridge)
        if abs(bridge_sign) != 1:
            raise ValueError("invalid bridge character certificate")
        v = int(bridge_sign < 0)
        for fn, (_,n,m,offset,start) in zip(evaluators,model.cores):
            z = cs.characters(model.forms[start:start+n], x)
            leaves = (x >> offset) & ((1 << (2*m))-1)
            v ^= fn(z | (leaves << n))
        return v
    return evaluate


def _two_layout(anf, groups):
    layout = sum(groups, ())
    old_axes = [1 << layout.index(i) for i in range(anf.width)]
    terms = {matvec(old_axes, t) for t in anf.terms}
    try:
        multi = cs.MultiCenter(anf.width, len(groups[0]), (len(groups[1]),len(groups[3])), terms)
        fn = _multi_value(multi)
        if _expand(anf.width, lambda x: fn(matvec(old_axes,x))) == anf.terms:
            return _PhysicalIsland(AdaptedIsland(multi), old_axes)
    except ValueError:
        pass
    return None


def recover_permuted_two_center(width, raw_gates_or_anf):
    anf = _to_anf(width, raw_gates_or_anf)
    tensor = slices((t for t in anf.terms if t.bit_count() == 3), width)
    for pair in combinations(_quotients(tensor), 2):
        groups = _classify(anf, pair)
        if groups:
            result = _two_layout(anf, groups)
            if result:
                return result
    return None


def recognize_two_center(width, raw_gates_or_anf, leaf_sizes=None):
    """Contiguous center,L1,R1,L2,R2 with optional supplied leaf widths."""
    anf = _to_anf(width, raw_gates_or_anf)
    if leaf_sizes is not None:
        if (not isinstance(leaf_sizes,(tuple,list)) or len(leaf_sizes) != 2
                or any(type(m) is not int or m < 1 for m in leaf_sizes)
                or width-2*sum(leaf_sizes) < 2):
            raise ValueError("invalid two-center leaf widths")
        guesses = [leaf_sizes]
    else:
        guesses = ((a,b) for a in range(1,width//2) for b in range(1,(width-2)//2-a+1))
    for a,b in guesses:
        offset = 0
        groups = []
        for length in (width-2*(a+b),a,a,b,b):
            groups.append(tuple(range(offset,offset+length)))
            offset += length
        result = _two_layout(anf, tuple(groups))
        if result:
            return result
    return None


# Binary centroid and K-linear coordinate algebra.
def _centroid(tensor):
    w = len(tensor)
    if len(echelon(v for row in tensor for v in row)) != w:
        return None
    eqs = ((tensor[j][k] << (w*i)) ^ (tensor[i][k] << (w*j))
           for i,j in combinations(range(w),2) for k in range(w))
    centroid = kernel(echelon(eqs), w*w)
    n, mask = len(centroid), (1 << w)-1
    if not n or w % n or w//n < 3 or not (w//n) % 2:
        return None
    matrices = [tuple((v >> (w*i)) & mask for i in range(w)) for v in centroid]
    for a in matrices:
        line = orbit(a, 1, n)
        span = Span(line)
        if len(span.basis) != n:
            continue
        rem, rel = span.reduce(matvec(a, line[-1]))
        if rem:
            continue
        try:
            f = BinaryField((1 << n) | rel)
        except ValueError:
            continue
        basis = module_basis(a, n)
        if basis is None:
            continue
        # Test the entire algebra on every column, not just its cyclic witness.
        scalars = [span.reduce(b[0]) for b in matrices]
        if any(rem for rem,s in scalars) or len(echelon(s for _,s in scalars)) != n:
            continue
        if all(matvec(b, v) == matvec(basis, f.mul(s, 1 << (i%n)) << (n*(i//n)))
               for b,(_,s) in zip(matrices,scalars) for i,v in enumerate(basis)):
            return f, basis
    return None


class _Space:
    """Packed K-vectors. Each coordinate occupies n consecutive bits."""
    def __init__(self, f, d):
        self.f, self.d, self.n = f, d, f.degree
        self.mask = (1 << self.n)-1
        self.axes = _axes(self.n*d)[::self.n]

    def entries(self, v):
        return [(v >> (self.n*i)) & self.mask for i in range(self.d)]

    def pack(self, vals):
        return sum(a << (self.n*i) for i,a in enumerate(vals))

    def scale(self, a, v):
        return self.pack(self.f.mul(a, u) for u in self.entries(v))

    def combine(self, cols, coeffs):
        return reduce(xor, (self.scale(a,v) for a,v in zip(coeffs,cols) if a), 0)

    def null(self, rows):
        f, d = self.f, self.d
        piv = {}
        for row in rows:
            row = list(row)
            for i in range(d):
                a = row[i]
                if not a:
                    continue
                if i not in piv:
                    piv[i] = [f.mul(v, f.inv(a)) for v in row]
                    break
                row = [v ^ f.mul(a,b) for v,b in zip(row,piv[i])]
        result = []
        for free in range(d):
            if free in piv:
                continue
            vals = [int(i == free) for i in range(d)]
            for i in sorted(piv, reverse=True):
                vals[i] = reduce(xor, (f.mul(a,b) for a,b in zip(vals,piv[i])), 0)
            result.append(self.pack(vals))
        return result


def _tensor_lift(tensor, basis, space):
    n, d, f = space.n, space.d, space.f
    dual = cs.trace_coordinates(f)
    tau = {}
    for i,j,k in combinations(range(d),3):
        y, z = basis[n*j], basis[n*k]
        row = reduce(xor, (matvec(tensor[h], z) for h in bits(y)), 0)
        traces = sum(cs.parity(row & basis[n*i+t]) << t for t in range(n))
        tau[i,j,k] = matvec(dual, traces)
    return tau


def _wedge(space, tau):
    for four in combinations(range(space.d),4):
        row = [0]*space.d
        for i in four:
            row[i] = tau[tuple(j for j in four if j != i)]
        yield row


def _mixed_coeffs(f, at_one, at_s, s=2):
    """Solve u+v=at_one, su+s^2 v=at_s in K."""
    v = f.mul(at_s ^ f.mul(s,at_one), f.inv(s ^ f.square(s)))
    return at_one ^ v, v


def _interpolate(phase, space, tau):
    """Recover every coefficient of the ordinary homogeneous K-cubic."""
    f, n = space.f, space.n
    probes, cubes = [], Span()
    for s in _points(n, 2):
        c = f.pow(s,3)
        if cubes.reduce(c)[0]:
            probes.append(s)
            cubes = Span([f.pow(a,3) for a in probes])
    if len(probes) != n:
        raise ValueError("cubes do not span the field")
    gram = [sum(f.trace(f.mul(f.pow(s,3),e)) << j for j,s in enumerate(probes))
            for e in _axes(n)]
    dual = inverse(gram)
    def value(x):
        return matvec(dual, sum(phase(space.scale(s,x)) << j for j,s in enumerate(probes)))
    coeffs = dict(tau)
    axes = space.axes
    diag = [value(e) for e in axes]
    for i,a in enumerate(diag):
        coeffs[i,i,i] = a
    for i,j in combinations(range(space.d),2):
        def mixed(t):
            return value(axes[i] ^ space.scale(t,axes[j])) ^ diag[i] ^ f.mul(f.pow(t,3),diag[j])
        coeffs[i,i,j], coeffs[i,j,j] = _mixed_coeffs(f, mixed(1), mixed(2))
    coeffs = [(ijk,c) for ijk,c in coeffs.items() if c]
    def polynomial(x):
        vals = space.entries(x)
        return reduce(xor, (f.mul(f.mul(c,vals[i]), f.mul(vals[j],vals[k]))
                            for (i,j,k),c in coeffs), 0)
    return polynomial


def _line(f, space, P, p, v):
    """The four coefficients of P(p+t v)."""
    a, d = P(p), P(v)
    def mixed(t):
        return P(p ^ space.scale(t,v)) ^ a ^ f.mul(f.pow(t,3),d)
    b,c = _mixed_coeffs(f, mixed(1), mixed(2))
    return a,b,c,d


def _factor_covectors(P, space):
    """Restrict a split ternary cubic to a separating line and lift a factor
    using the gradient at a simple root. Seven directions suffice (q>=8).
    """
    f = space.f
    pts = [space.pack((1,t,f.square(t))) for t in range(7)]
    for v in pts:
        if not P(v):
            continue
        for p in pts:
            line = _line(f, space, P, p, v)
            monic = [f.mul(c,f.inv(line[-1])) for c in line]
            try:
                factor = one_irreducible_factor(f, monic)
            except ValueError:
                continue
            if len(factor) == 2:
                root = p ^ space.scale(factor[0],v)
                grad = [_line(f,space,P,root,e)[1] for e in space.axes]
                if any(grad):
                    yield grad


def _small_covectors(space):
    q = 1 << space.n
    for i in range(3):
        for tail in product(range(q), repeat=2-i):
            yield [0]*i+[1,*tail]


def _hyperbolic(space, basis, Q):
    """Construct a Witt basis, or reject the nonsplit last plane."""
    f = space.f
    def B(x,y):
        return Q(x^y) ^ Q(x) ^ Q(y)
    def plane(basis):
        x = basis[0]
        y = next((v for v in basis[1:] if B(x,v)), None)
        if y is None:
            raise ValueError("degenerate leaf polar")
        k = B(x,y)
        other = [v for v in basis[1:] if v != y]
        y = space.scale(f.inv(k),y)
        return x,y, [v ^ space.scale(B(v,y),x) ^ space.scale(B(v,x),y) for v in other]
    left, right = [], []
    while basis:
        x,y,rest = plane(basis)
        a,b = Q(x),Q(y)
        if a:
            # Q(t*x + y)=a*t^2 + t + b. An AS solution gives t.
            s = f.solve_artin(f.mul(a,b))
            if s is not None:
                x = y ^ space.scale(f.mul(s,f.inv(a)),x)
            elif rest:
                u,v,_ = plane(rest)
                u = next(h for h in (u,v,u^v) if Q(h))
                ratio = f.mul(a,f.inv(Q(u)))
                x ^= space.scale(f.pow(ratio, 1 << (space.n-1)),u)
            else:
                raise ValueError("nonsplit quadratic plane")
        if Q(x):
            raise ValueError("failed isotropic vector")
        # Use all old vectors: x may mix two original planes.
        y = next((v for v in basis if B(x,v)), None)
        if y is None:
            raise ValueError("singular pairing")
        y = space.scale(f.inv(B(x,y)),y)
        y ^= space.scale(Q(y),x)
        left.append(x)
        right.append(y)
        projected = [v ^ space.scale(B(v,y),x) ^ space.scale(B(v,x),y) for v in basis]
        # Choose a K-basis of the projected span via binary scalar orbits.
        piv = {}
        basis = []
        for v in projected:
            h = v
            while h and h.bit_length()-1 in piv:
                h ^= piv[h.bit_length()-1]
            if h:
                basis.append(v)
                piv = echelon([*piv.values(), *(space.scale(a,v) for a in _axes(space.n))])
    return left + right


def _quadratic(space, value):
    """Interpolate a homogeneous quadratic on K^d from its basis and pair values."""
    f = space.f
    diag = [value(e) for e in space.axes]
    cross = [(i,j,value(space.axes[i]^space.axes[j]) ^ diag[i] ^ diag[j])
             for i,j in combinations(range(space.d),2)]
    def Q(v):
        xs = space.entries(v)
        return (reduce(xor, (f.mul(a,f.square(x)) for a,x in zip(diag,xs) if a and x), 0)
                ^ reduce(xor, (f.mul(c,f.mul(xs[i],xs[j])) for i,j,c in cross if c), 0))
    return Q


def _canonical_core(f, r):
    n = f.degree
    gram = inverse(cs.trace_coordinates(f))
    blocks = [[g << (i*n) for g in gram] for i in range(2*r+1)]
    maps = (blocks[0], sum(blocks[1:r+1],[]), sum(blocks[r+1:],[]))
    return AdaptedIsland(FieldFourier(f,f.modulus,r,maps,0))


def _fit_chart(anf, phase, space, basis, covector, P):
    f, n, w = space.f, space.n, anf.width
    pivot = next(i for i,c in enumerate(covector) if c)
    section = space.scale(f.inv(covector[pivot]),space.axes[pivot])
    leaves = space.null([covector])
    leaf = _Space(f,len(leaves))

    def lift(v):
        return space.combine(leaves,leaf.entries(v))

    if any(phase(lift(x)) for x in _points(w-n, 3)):
        return None
    if P is None:
        delta = phase(section)
        if any(phase(space.scale(z,section)) != delta for z in range(1,1 << n)):
            return None
        dual = cs.trace_coordinates(f)
        def refined(v):
            x = lift(v)
            return matvec(dual,sum((phase(space.scale(z,section)^x) ^ delta) << i
                                   for i,z in enumerate(_axes(n))))
        prime = _quadratic(leaf, refined)
        A = next((v for v in _points(w-n,2) if f.trace(prime(v)) == delta), None)
        if A is None:
            return None
        at_A = prime(A)
        def Q(v):
            val = prime(v)
            return val ^ f.square(prime(v^A) ^ val ^ at_A)
    else:
        # P(v+t*section) = t Q(v) + t^2 B(v,A) + t^3 Q(A).
        def line(v):
            return _line(f,space,P,lift(v),section)
        Q = _quadratic(leaf,lambda v: line(v)[1])
        def pairings(v):
            return leaf.pack(Q(v^e) ^ Q(v) ^ Q(e) for e in leaf.axes)
        span = Span(pairings(e) for e in _axes(w-n))
        if len(span.basis) != w-n:
            return None
        A = span.solve(leaf.pack(line(e)[2] for e in leaf.axes))
        if Q(A) != P(section):
            return None

    pairs = _hyperbolic(leaf, list(leaf.axes), Q)
    chart = [section ^ lift(A), *map(lift,pairs)]
    to_physical = [matvec(basis, space.scale(a,v)) for v in chart for a in _axes(n)]
    matrix = inverse(to_physical)
    def recovered(x):
        v = matvec(matrix,x)
        return _pure_value(f,space.entries(v))
    if _expand(w,recovered) != anf.terms:
        return None
    return _PhysicalIsland(_canonical_core(f,leaf.d//2), matrix)


def recover_gl_pure_core(width, raw_gates_or_anf, rng=None):
    """Blind deterministic recovery. rng is accepted for API compatibility.

    matrix contains the columns of M_rec, old primal input = M_rec * physical.
    A valid chart certifies precisely the linear orbit (no translation or twist).
    """
    _positive(width, "width")
    anf = raw_gates_or_anf if isinstance(raw_gates_or_anf, ANF) else ANF.from_gates(width, raw_gates_or_anf)
    if anf.width != width:
        raise ValueError("ANF width differs from requested width")
    if 0 in anf.terms or width < 3:
        return None
    tensor = slices((t for t in anf.terms if t.bit_count() == 3), width)
    algebra = _centroid(tensor)
    if algebra is None:
        return None
    f, basis = algebra
    space = _Space(f,width//f.degree)
    tau = _tensor_lift(tensor,basis,space)
    def phase(x):
        return anf(matvec(basis,x))
    P = _interpolate(phase,space,tau) if space.n >= 3 else None
    if space.d > 3:
        line = space.null(_wedge(space,tau))
        if len(line) != 1:
            return None
        covectors = [space.entries(line[0])]
    else:
        covectors = _small_covectors(space) if P is None else _factor_covectors(P,space)
    for covector in covectors:
        try:
            model = _fit_chart(anf,phase,space,basis,covector,P)
        except ValueError:
            continue
        if model:
            return model
    return None
