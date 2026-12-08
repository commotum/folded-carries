"""Single-copy Fourier evaluation and sampling for finite-field trilinear forms."""

from dataclasses import dataclass

from .elliptic import elliptic_trace
from .finite_field import (
    BinaryField,
    echelon,
    inverse,
    matvec,
    phase_layers,
    positions,
    strip_quadratic_origin,
    transpose,
)


def coordinates(columns, value):
    """Express a vector in independent columns, or return None outside their span."""
    n = len(columns)
    pivots = echelon((col << n) | (1 << i) for i, col in enumerate(columns))
    row = value << n
    while row >> n:
        j = row.bit_length() - 1
        if j not in pivots:
            return None
        row ^= pivots[j]
    return row


def orbit(matrix, start, n):
    result = [start]
    for _ in range(n - 1):
        result.append(matvec(matrix, result[-1]))
    return result


def module_basis(matrix, n):
    """Find a field-polynomial basis on each generated summand."""
    m = len(matrix)
    columns = []
    pivots = {}
    for i in range(m):
        v = 1 << i
        while v and v.bit_length() - 1 in pivots:
            v ^= pivots[v.bit_length() - 1]
        if v:
            columns.extend(orbit(matrix, 1 << i, n))
            pivots = echelon(columns)
            if len(pivots) != len(columns):
                return None
    return columns


def recover_field(slices_list, m):
    """Recover a common field action of dimension n from binary m x m slices."""
    n = len(slices_list)
    reference = slices_list[0]
    try:
        ref_inverse = inverse(reference)
    except ValueError:
        return None
    normalized = [tuple(matvec(ref_inverse, col) for col in a) for a in slices_list]
    for generator in normalized:
        line = orbit(generator, 1, n)
        if len(echelon(line)) != n:
            continue
        relation = coordinates(line, matvec(generator, line[-1]))
        if relation is None:
            continue
        modulus = (1 << n) | relation
        try:
            field = BinaryField(modulus)
        except ValueError:
            continue
        scalars = [coordinates(line, a[0]) for a in normalized]
        if None in scalars or len(echelon(scalars)) != n:
            continue
        basis = module_basis(generator, n)
        if basis is None:
            continue
        if any(
            matvec(a, v) != matvec(basis, field.mul(scalar, 1 << (i % n)) << (i // n * n))
            for a, scalar in zip(normalized, scalars)
            for i, v in enumerate(basis)
        ):
            continue
        return field, scalars, basis, [matvec(reference, v) for v in basis]
    return None


@dataclass
class FieldFourier:
    field: BinaryField
    modulus: int
    rank: int
    output_maps: tuple
    linear: int
    final_phase: tuple = ()
    origin: int = 0
    phase_bit: int = 0

    def __post_init__(self):
        self.inverse_map = inverse([v for group in self.output_maps for v in group])

    @classmethod
    def find(cls, initial, operations, groups=None):
        width = len(initial)
        operations = tuple(operations)
        stages = phase_layers(initial, operations)
        if stages is None or len(stages) != 1:
            return None
        depths = [0] * width
        final_phase = set()
        for name, *wires in operations:
            if name == "H":
                depths[wires[0]] += 1
            elif depths[wires[0]] == 2:
                final_phase.symmetric_difference_update([sum(1 << w for w in wires)])
        if groups is not None:
            layouts = [groups]
        else:
            layouts = []
            for n in range(1, width // 3 + 1):
                m = (width - n) // 2
                if width == 2 * m + n and not m % n:
                    layouts.append((range(n), range(n, n + m), range(n + m, width)))
        for layout in layouts:
            reader = cls.from_phase(width, stages[0], layout)
            if reader is not None:
                reader.final_phase = tuple(final_phase)
                return reader
        return None

    @classmethod
    def from_phase(cls, width, phase, groups):
        """Layout order is (shared field center, left vector, right vector)."""
        center, left, right = (tuple(g) for g in groups)
        n, m = len(center), len(left)
        if (
            not n
            or not m
            or m % n
            or len(right) != m
            or sorted((*center, *left, *right)) != list(range(width))
        ):
            raise ValueError("invalid tripartite field layout")
        index = {
            v: (g, i)
            for g, wires in enumerate((center, left, right))
            for i, v in enumerate(wires)
        }
        phase = set(phase)
        phase_bit = int(0 in phase)
        origin = 0
        if any(t.bit_count() == 2 for t in phase):
            repair = strip_quadratic_origin(phase, width)
            if repair is None:
                return None
            cubics, origin, output_xor = repair
            phase_bit ^= sum(origin & t == t for t in cubics) % 2
            phase = set(cubics) | {1 << i for i in positions(output_xor)}
        slices_list = [[0] * m for _ in center]
        linear = 0
        for term in phase:
            if term < 0 or term >> width:
                raise ValueError("phase outside the layout")
            if term.bit_count() <= 1:
                linear |= term
                continue
            triple = sorted(index[w] for w in positions(term))
            if [g for g, _ in triple] != [0, 1, 2]:
                return None
            i, j, k = [v for _, v in triple]
            slices_list[i][k] ^= 1 << j
        recovered = recover_field(slices_list, m)
        if recovered is None:
            return None
        field, scalars, basis, left_dual = recovered
        gram = [
            sum(field.trace(field.mul(1 << i, 1 << j)) << i for i in range(n))
            for j in range(n)
        ]
        center_map = [matvec(transpose(scalars, n), v) for v in gram]
        right_inv_t = transpose(inverse(basis), m)
        right_map = [matvec(right_inv_t, gram[i % n] << (i // n * n)) for i in range(m)]
        maps = tuple(
            tuple(matvec([1 << w for w in group], v) for v in columns)
            for group, columns in zip((center, left, right), (center_map, left_dual, right_map))
        )
        return cls(
            field,
            field.modulus,
            m // n,
            maps,
            linear,
            origin=origin,
            phase_bit=phase_bit,
        )

    def decode(self, gamma, alpha, beta):
        center, left, right = self.output_maps
        return self.linear ^ matvec(center, gamma) ^ matvec(left, alpha) ^ matvec(right, beta)

    def dot(self, alpha, beta):
        n = self.field.degree
        mask = (1 << n) - 1
        product = 0
        for _ in range(self.rank):
            product ^= self.field.mul(alpha & mask, beta & mask)
            alpha >>= n
            beta >>= n
        return product

    def signed_word(self, word):
        labels = matvec(self.inverse_map, word ^ self.linear)
        n, m = self.field.degree, self.field.degree * self.rank
        gamma = labels % (1 << n)
        a, b = (labels >> n) % (1 << m), labels >> (n + m)
        coefficient = self.coefficient(gamma, a, b, self.dot(a, b))
        sign = self.phase_bit + ((word ^ self.linear) & self.origin).bit_count()
        sign += sum(word & t == t for t in self.final_phase)
        return -coefficient if sign % 2 else coefficient

    def coefficient(self, gamma, alpha, beta, product):
        """Signed integer amplitude in units q^(-rank-1), before squaring."""
        q = 1 << self.field.degree
        if not alpha and not beta:
            return q**self.rank + (q - 1 if not gamma else -1)
        if not product or not gamma:
            return q - 1 if not (product or gamma) else -1
        a = self.field.mul(product, gamma)
        return -elliptic_trace(self.modulus, self.field.square(a))

    def sample(self, getbits, accuracy_bits):
        """Return a decoded word at TV error <= 2^-accuracy_bits, with a hard cutoff."""
        if type(accuracy_bits) is not int or accuracy_bits < 1:
            raise ValueError("accuracy_bits must be a positive integer")
        n = self.field.degree
        m = n * self.rank
        alpha = beta = gamma = 0
        if getbits(n):
            alpha, beta = getbits(m), getbits(m)
        c = self.dot(alpha, beta)
        if not c and (alpha or beta):
            if getbits(n) == 0:
                for _ in range(accuracy_bits):
                    gamma = getbits(n)
                    if gamma:
                        break
        else:
            envelope_bits = (n if c else 2 * m) + 2
            for _ in range(8 * accuracy_bits):
                trial = getbits(n)
                weight = self.coefficient(trial, alpha, beta, c)
                if getbits(envelope_bits) < weight**2:
                    gamma = trial
                    break
        return self.decode(gamma, alpha, beta)
