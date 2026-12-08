"""Deterministic GF(2) linear algebra and characteristic-two finite-field arithmetic.

Field elements are packed integers with constant term in bit 0. In a tower
extension, the coefficient of X**j occupies the j-th block of base.degree bits.
All public bit masks are little-endian.
"""

from functools import cached_property, lru_cache
from itertools import combinations, permutations, product

from .native_kernel import invert_matrix as _native_invert_matrix


# ---------------------------------------------------------------------------
# GF(2) bit-vector & linear-algebra primitives
# ---------------------------------------------------------------------------

def bits(mask):
    """Yield set single-bit masks from LSB to MSB."""
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def toggle(terms, mask):
    """Symmetric-difference insert/delete of a Boolean monomial mask."""
    if mask in terms:
        terms.remove(mask)
    else:
        terms.add(mask)


def positions(mask):
    """Yield indices of set bits in a nonnegative integer mask."""
    for bit in bits(mask):
        yield bit.bit_length() - 1


def echelon(rows):
    """Reduce binary vectors to a dict mapping pivot bit index -> pivot row."""
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return pivots


def kernel(pivots, width):
    """Return a basis of the right kernel of an echelonized binary matrix."""
    free = ((1 << width) - 1) ^ sum(1 << j for j in pivots)
    result = []
    ordered = sorted(pivots.items())
    for v in bits(free):
        for j, row in ordered:
            if (row & v).bit_count() & 1:
                v |= 1 << j
        result.append(v)
    return result


def matvec(columns, v):
    """Multiply binary matrix (given as column masks) by bit vector v."""
    result = 0
    for j in positions(v):
        result ^= columns[j]
    return result


def transpose(columns, width):
    """Transpose a binary matrix given by column masks of given row width."""
    return [sum(((v >> j) & 1) << i for i, v in enumerate(columns)) for j in range(width)]


def inverse(columns):
    """Invert a nonsingular square binary matrix given as column masks."""
    columns = tuple(columns)
    n = len(columns)
    if not n:
        return []
    if min(columns) < 0 or max(columns).bit_length() > n:
        raise ValueError("expected square binary column masks")
    native = _native_invert_matrix(columns)
    if native is not None:
        return native

    # Index augmented pivot rows by bit length. A pivot above the low n
    # witness bits represents a nonzero column in the original matrix.
    pivots = [0] * (2 * n + 1)
    for i, column in enumerate(columns):
        row = (column << n) | (1 << i)
        while (width := row.bit_length()) > n:
            pivot = pivots[width]
            if not pivot:
                pivots[width] = row
                break
            row ^= pivot
        else:
            raise ValueError("singular coordinate change")

    result = []
    for width in range(n + 1, 2 * n + 1):
        leading = 1 << (width - 1)
        row = pivots[width] ^ leading
        while (k := row.bit_length()) > n:
            row ^= pivots[k]
        pivots[width] = leading | row
        result.append(row)
    return result


def slices(cubics, width):
    """Return slice[j][k] = covector mask x -> T(x, e_j, e_k) of a cubic phase."""
    result = [[0] * width for _ in range(width)]
    for term in cubics:
        for i, j, k in permutations(positions(term)):
            result[j][k] |= 1 << i
    return result


def phase_layers(bitstring, operations):
    """Recover full-H boundaries even when independent gate events interleave."""
    n = len(bitstring)
    rounds = [0] * n
    layers = {}
    for name, *wires in operations:
        if name == "H":
            rounds[wires[0]] += 1
        elif name in ("Z", "CZ", "CCZ"):
            d = rounds[wires[0]]
            if any(rounds[w] != d for w in wires):
                return None
            if d:
                toggle(layers.setdefault(d, set()), sum(1 << w for w in wires))
        else:
            return None
    if len(set(rounds)) != 1 or rounds[0] < 2:
        return None
    phases = [layers.get(i, set()) for i in range(1, rounds[0])]
    for i, b in enumerate(bitstring):
        if b == "1":
            toggle(phases[0], 1 << i)
    return phases


def _pair_bit(pair):
    i, j = positions(pair)
    return 1 << (j * (j - 1) // 2 + i)


def _contractions(terms, logical, width):
    mask = (1 << logical) - 1
    columns = [0] * width
    for term in terms:
        if term < 0 or term >> width or term.bit_count() > 3:
            raise ValueError("expected Boolean phase terms of degree at most three")
        if term.bit_count() == 3:
            for j in positions(term):
                rest = term ^ (1 << j)
                if rest & mask == rest:
                    columns[j] ^= _pair_bit(rest)
    return columns


def _value(terms, x):
    return sum(x & m == m for m in terms) % 2


class FourierOrigins:
    """Detect input translations absorbing degree-2 terms into a cubic phase."""

    def __init__(self, base, width):
        self.base = frozenset(base)
        self.width = width
        columns = _contractions(self.base, width, width)
        self.pivots = echelon((v << width) | (1 << i) for i, v in enumerate(columns))

    def repair(self, target):
        """Find (d, L) with target(x) = base(x + d) + L.x + const, or None."""
        target = frozenset(target)
        delta = self.base ^ target
        packed = 0
        for term in delta:
            if term < 0 or term >> self.width:
                raise ValueError("phase outside the logical register")
            if term.bit_count() > 2:
                return None
            if term.bit_count() == 2:
                packed ^= _pair_bit(term)
        row = packed << self.width
        while row >> self.width:
            pivot = self.pivots.get(row.bit_length() - 1)
            if pivot is None:
                return None
            row ^= pivot
        origin = row
        constant = _value(target, 0) ^ _value(self.base, origin)
        linear = 0
        for j in range(self.width):
            bit = 1 << j
            linear |= (constant ^ _value(target, bit) ^ _value(self.base, origin ^ bit)) << j
        return origin, linear


def strip_quadratic_origin(terms, width):
    """Return (cubic terms, input translation, output XOR) for a compatible phase."""
    terms = frozenset(terms)
    cubics = frozenset(m for m in terms if m.bit_count() == 3)
    result = FourierOrigins(cubics, width).repair(terms)
    return None if result is None else (cubics, *result)


# ---------------------------------------------------------------------------
# Characteristic-two finite fields and polynomial factorization
# ---------------------------------------------------------------------------

def _trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def poly_add(a, b):
    if len(a) < len(b):
        a, b = b, a
    result = list(a)
    for i, c in enumerate(b):
        result[i] ^= c
    return _trim(result)


def poly_mul(field, a, b):
    if not a or not b:
        return []
    result = [0] * (len(a) + len(b) - 1)
    nonzero = [(j, coeff) for j, coeff in enumerate(b) if coeff]
    for i, c in enumerate(a):
        if c:
            for j, d in nonzero:
                result[i + j] ^= field.mul(c, d)
    return _trim(result)


def poly_square(field, a):
    if not a:
        return []
    result = [0] * (2 * len(a) - 1)
    result[::2] = [field.square(c) for c in a]
    return _trim(result)


def poly_divmod(field, a, b):
    a, b = _trim(list(a)), _trim(list(b))
    if not b:
        raise ZeroDivisionError("zero polynomial divisor")
    if len(a) < len(b):
        return [], a
    inv = field.inv(b[-1]) if b[-1] != 1 else 1
    nonzero = [(j, c) for j, c in enumerate(b[:-1]) if c]
    quotient = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        coeff = field.mul(a.pop(), inv)
        quotient[shift] = coeff
        for j, c in nonzero:
            a[shift + j] ^= field.mul(coeff, c)
        _trim(a)
    return quotient, a


def poly_gcd(field, a, b):
    a, b = _trim(list(a)), _trim(list(b))
    while b:
        a, b = b, poly_divmod(field, a, b)[1]
    if not a or a[-1] == 1:
        return a
    unit = field.inv(a[-1])
    return [field.mul(c, unit) for c in a]


def _pack(poly, width):
    result = 0
    for c in reversed(poly):
        result = (result << width) | c
    return result


def _unpack(x, width):
    result = []
    mask = (1 << width) - 1
    while x:
        result.append(x & mask)
        x >>= width
    return result


def _insert(pivots, image, source):
    while image:
        column = image.bit_length() - 1
        if column not in pivots:
            pivots[column] = (image, source)
            return 0
        prev, witness = pivots[column]
        image ^= prev
        source ^= witness
    return source


class _Field:
    def _check(self, x):
        if not isinstance(x, int) or x < 0 or x.bit_length() > self.degree:
            raise ValueError("expected a canonical packed field element")

    def pow(self, a, k):
        self._check(a)
        if not isinstance(k, int):
            raise TypeError("expected an integer exponent")
        if k < 0:
            a, k = self.inv(a), -k
        result = 1
        while k:
            if k & 1:
                result = self.mul(result, a)
            k >>= 1
            if k:
                a = self.square(a)
        return result

    def trace(self, a):
        """Absolute trace to GF(2), including even extension degrees."""
        self._check(a)
        value = a
        for _ in range(1, self.degree):
            value = self.square(value) ^ a
        return value

    @cached_property
    def _artin_pivots(self):
        pivots = {}
        for j in range(self.degree):
            source = 1 << j
            _insert(pivots, self.square(source) ^ source, source)
        return pivots

    def solve_artin(self, value):
        """Return one u with u**2 + u = value, or None outside the image."""
        self._check(value)
        solution = 0
        while value:
            row = self._artin_pivots.get(value.bit_length() - 1)
            if row is None:
                return None
            image, preimage = row
            value ^= image
            solution ^= preimage
        return solution


def _binary_rem(a, b):
    size = b.bit_length()
    while a.bit_length() >= size:
        a ^= b << (a.bit_length() - size)
    return a


def _binary_gcd(a, b):
    while b:
        a, b = b, _binary_rem(a, b)
    return a


def _expand_byte(i):
    return sum(((i >> j) & 1) << (2 * j) for j in range(8))


_SQUARE = [_expand_byte(i) for i in range(256)]


def _binary_square(a, modulus):
    result, shift = 0, 0
    while a:
        result |= _SQUARE[a & 255] << shift
        a >>= 8
        shift += 16
    return _binary_rem(result, modulus)


# First candidates accepted by the deterministic search for the large scaling
# fields. verify_gram_inv.py regenerates these with the table disabled.
_PRECOMPUTED_MODULI = {
    251: (1 << 251) | (1 << 45) | 0b111,
    501: (1 << 501) | (1 << 332) | 0b111,
    1001: (1 << 1001) | (1 << 17) | 1,
    2001: (1 << 2001) | (1 << 169) | 1,
}


@lru_cache(maxsize=64)
def _validate_binary_modulus(modulus):
    """Cache successful Frobenius tests, including those made during search."""
    n = modulus.bit_length() - 1
    root = _binary_rem(2, modulus)
    xpower = root
    for _ in range(n // 2):
        xpower = _binary_square(xpower, modulus)
        if _binary_gcd(xpower ^ root, modulus) != 1:
            raise ValueError("reducible binary modulus")


class BinaryField(_Field):
    """GF(2)[X]/modulus, verified by the Frobenius irreducibility criterion."""

    def __init__(self, modulus):
        if not isinstance(modulus, int) or modulus < 2:
            raise ValueError("a positive-degree binary modulus is required")
        self.modulus = modulus
        self.degree = modulus.bit_length() - 1
        self.root = _binary_rem(2, modulus)
        if _PRECOMPUTED_MODULI.get(self.degree) != modulus:
            _validate_binary_modulus(modulus)

    def mul(self, a, b):
        self._check(a)
        self._check(b)
        if a < 2:
            return b if a else 0
        if b < 2:
            return a if b else 0
        result = 0
        while b:
            bit = b & -b
            result ^= a << (bit.bit_length() - 1)
            b ^= bit
        return _binary_rem(result, self.modulus)

    def square(self, a):
        self._check(a)
        return _binary_square(a, self.modulus)

    @cached_property
    def _trace_mask(self):
        # Newton sums s_k = Tr(alpha**k). In characteristic two the Newton
        # identity uses s_1,...,s_(k-1) and (k mod 2) * f_(n-k).
        mask = 0
        for k in range(1, self.degree):
            coeffs = self.modulus >> (self.degree - k)
            bit = ((coeffs & mask).bit_count() ^ (k & coeffs)) & 1
            mask |= bit << k
        return mask | (self.degree & 1)

    def trace(self, a):
        """Evaluate the absolute trace as a binary linear functional."""
        self._check(a)
        return (a & self._trace_mask).bit_count() & 1

    def inv(self, a):
        self._check(a)
        if not a:
            raise ZeroDivisionError("inverse of zero")
        r, s, u, v = a, self.modulus, 1, 0
        while r != 1:
            shift = r.bit_length() - s.bit_length()
            if shift < 0:
                r, s, u, v, shift = s, r, v, u, -shift
            r ^= s << shift
            u ^= v << shift
        return _binary_rem(u, self.modulus)


@lru_cache(maxsize=64)
def irreducible_modulus(n):
    """Return the lowest-weight (then lexicographically first) monic irreducible of degree n."""
    if type(n) is not int or n < 1:
        raise ValueError("degree must be a positive integer")
    if n == 1:
        return 3
    if n in _PRECOMPUTED_MODULI:
        return _PRECOMPUTED_MODULI[n]
    high = (1 << n) | 1
    # Prefer sparse trinomials, then pentanomials, then general odd polynomials.
    for mid in range(1, n):
        cand = high | (1 << mid)
        try:
            BinaryField(cand)
            return cand
        except ValueError:
            pass
    for a, b, c in combinations(range(1, n), 3):
        cand = high | (1 << a) | (1 << b) | (1 << c)
        try:
            BinaryField(cand)
            return cand
        except ValueError:
            pass
    for cand in range(high, 2 << n, 2):
        try:
            BinaryField(cand)
            return cand
        except ValueError:
            pass
    raise ArithmeticError(f"no irreducible binary polynomial found for degree {n}")


def _shift_mod(field, polynomial, modulus):
    shifted = [0, *polynomial]
    if len(shifted) == len(modulus):
        leading = shifted.pop()
        for j, c in enumerate(modulus[:-1]):
            if c:
                shifted[j] ^= field.mul(leading, c)
    return _trim(shifted)


def _fixed_separator(field, modulus):
    width = field.degree
    d = len(modulus) - 1
    pivots = {}
    x_even = [1]
    squares = [field.square(1 << j) for j in range(width)]
    for i in range(d):
        for j, coeff in enumerate(squares):
            source = 1 << (i * width + j)
            image = _pack([field.mul(coeff, c) for c in x_even], width) ^ source
            dependency = _insert(pivots, image, source)
            if dependency > 1:
                return _unpack(dependency, width)
        x_even = _shift_mod(field, _shift_mod(field, x_even, modulus), modulus)
    return None


@lru_cache(maxsize=64)
def _one_factor(field, modulus):
    if len(modulus) == 2:
        return modulus
    separator = _fixed_separator(field, modulus)
    if separator is None:
        return modulus
    part = poly_gcd(field, modulus, separator)
    other, rem = poly_divmod(field, modulus, part)
    if rem or min(len(part), len(other)) < 2:
        raise ArithmeticError("nonconstant fixed element failed to separate factors")
    return _one_factor(field, tuple(min((part, other), key=lambda f: (len(f), f))))


def _monic(field, poly):
    coeffs = tuple(poly)
    if len(coeffs) < 2 or coeffs[-1] != 1:
        raise ValueError("expected a positive-degree monic polynomial")
    if any(not isinstance(c, int) or c < 0 or c.bit_length() > field.degree for c in coeffs):
        raise ValueError("coefficient outside the base field")
    return coeffs


def one_irreducible_factor(base, poly):
    """Deterministically return one monic irreducible factor of a squarefree polynomial."""
    modulus = _monic(base, poly)
    derivative = [modulus[i] if i & 1 else 0 for i in range(1, len(modulus))]
    if poly_gcd(base, modulus, derivative) != [1]:
        raise ValueError("a squarefree polynomial is required")
    return list(_one_factor(base, modulus))


class ExtensionField(_Field):
    """A monic irreducible polynomial extension with the base field in the low bits."""

    def __init__(self, base, coeffs_ascending_monic):
        self.base = base
        self.modulus = _monic(base, coeffs_ascending_monic)
        self.relative_degree = len(self.modulus) - 1
        self.degree = self.relative_degree * base.degree
        if tuple(one_irreducible_factor(base, self.modulus)) != self.modulus:
            raise ValueError("reducible extension modulus")
        self.root = self.modulus[0] if self.relative_degree == 1 else 1 << base.degree
        self._lower = [(i, c) for i, c in enumerate(self.modulus[:-1]) if c]
        self._coeff = getattr(base, "_delegate", None) or base
        self._delegate = self._coeff if self.relative_degree == 1 else None

    def _reduce(self, a):
        d = self.relative_degree
        while len(a) > d:
            shift = len(a) - d - 1
            leading = a.pop()
            if leading:
                for j, c in self._lower:
                    a[shift + j] ^= self._coeff.mul(leading, c)
        return _pack(a, self.base.degree)

    def mul(self, a, b):
        self._check(a)
        self._check(b)
        if self._delegate is not None:
            return self._delegate.mul(a, b)
        if a < 2:
            return b if a else 0
        if b < 2:
            return a if b else 0
        width = self.base.degree
        return self._reduce(poly_mul(self._coeff, _unpack(a, width), _unpack(b, width)))

    def square(self, a):
        self._check(a)
        if self._delegate is not None or a.bit_length() <= self.base.degree:
            return self._coeff.square(a)
        return self._reduce(poly_square(self._coeff, _unpack(a, self.base.degree)))

    def inv(self, a):
        self._check(a)
        if not a:
            raise ZeroDivisionError("inverse of zero")
        width = self.base.degree
        if self._delegate is not None or a.bit_length() <= width:
            return self._coeff.inv(a)
        r, s = self.modulus, _unpack(a, width)
        u, v = [], [1]
        while s:
            q, rem = poly_divmod(self._coeff, r, s)
            r, s = s, rem
            u, v = v, poly_add(u, poly_mul(self._coeff, q, v))
        scale = self._coeff.inv(r[0])
        return self._reduce([self._coeff.mul(c, scale) for c in u])
