"""Deterministic Schoof trace for Y^2 + XY = X^3 + b over GF(2^n), b nonzero."""

from functools import lru_cache, partial
from math import isqrt

from .finite_field import (
    BinaryField,
    ExtensionField,
    one_irreducible_factor,
    poly_add,
    poly_mul,
    poly_square,
)


def division_polynomial(field, b, index):
    """General Weierstrass division polynomials specialized to a1=1, a6=b."""
    mul = partial(poly_mul, field)
    square = partial(poly_square, field)

    @lru_cache(maxsize=None)
    def psi(j):
        if j < 5:
            return ([], [1], [0, 1], [b, 0, 0, 1, 1], [0, 0, b, 0, 0, 0, 1])[j]
        m = j // 2
        if j % 2:
            left = mul(psi(m + 2), mul(psi(m), square(psi(m))))
            right = mul(psi(m - 1), mul(psi(m + 1), square(psi(m + 1))))
            return poly_add(left, right)
        left = mul(psi(m + 2), square(psi(m - 1)))
        right = mul(psi(m - 2), square(psi(m + 1)))
        numerator = mul(psi(m), poly_add(left, right))
        if not numerator or numerator[0]:
            raise ArithmeticError("division-polynomial numerator must be divisible by X")
        return numerator[1:]

    if index < 1:
        raise ValueError("division index must be positive")
    return psi(index)


def add_points(field, p, other):
    """Affine binary Weierstrass group law; None represents infinity."""
    if p is None:
        return other
    if other is None:
        return p
    x, y = p
    u, v = other
    if x == u:
        if y != v or x == 0:
            return None
        slope = x ^ field.mul(y, field.inv(x))
    else:
        slope = field.mul(y ^ v, field.inv(x ^ u))
    result_x = field.square(slope) ^ slope ^ x ^ u
    result_y = field.mul(slope, x ^ result_x) ^ result_x ^ y
    return result_x, result_y


def multiply_point(field, scalar, p):
    result = None
    while scalar > 0:
        if scalar & 1:
            result = add_points(field, result, p)
        scalar >>= 1
        if scalar:
            p = add_points(field, p, p)
    return result


def torsion_point(base, b, prime):
    """Adjoin one x-coordinate, then an Artin-Schreier root if needed."""
    division = division_polynomial(base, b, prime)
    factor = one_irreducible_factor(base, division)
    if len(factor) == 2:
        field, x = base, factor[0]
    else:
        field = ExtensionField(base, factor)
        x = field.root
    rhs = x ^ field.mul(b, field.inv(field.square(x)))
    t = field.solve_artin(rhs)
    if t is None:
        field = ExtensionField(field, [rhs, 1, 1])
        t = field.root
    return field, (x, field.mul(x, t))


def trace_mod_prime(base, b, prime):
    """Read t mod an odd prime from pi^2 P + [q]P = [t] pi P."""
    field, point = torsion_point(base, b, prime)
    q = 1 << base.degree
    pi = tuple(field.pow(c, q) for c in point)
    pi2 = tuple(field.pow(c, q) for c in pi)
    target = add_points(field, pi2, multiply_point(field, q % prime, point))
    multiple = None
    for residue in range(prime):
        if multiple == target:
            return residue
        multiple = add_points(field, multiple, pi)
    raise ArithmeticError("Frobenius characteristic equation has no torsion solution")


@lru_cache(maxsize=4096)
def elliptic_trace(modulus: int, b: int) -> int:
    """Return 2^n + 1 - #E_b(F_{2^n}) for an irreducible packed binary modulus."""
    field = BinaryField(modulus)
    q = 1 << field.degree
    if type(b) is not int or not 0 < b < q:
        raise ValueError("b must be a nonzero element of the base field")
    period = 4
    residue = (q + 1) % period
    candidate = 3
    while period * period <= 16 * q:
        if all(candidate % d for d in range(3, isqrt(candidate) + 1, 2)):
            local = trace_mod_prime(field, b, candidate)
            adjustment = (local - residue) * pow(period, -1, candidate) % candidate
            residue += period * adjustment
            period *= candidate
        candidate += 2
    trace = residue if residue <= period // 2 else residue - period
    if trace * trace > 4 * q:
        raise ArithmeticError("reconstructed trace is outside the Hasse interval")
    return trace
