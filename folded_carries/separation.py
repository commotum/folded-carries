"""Resource lower-bound certificates and exact finite-size separation checks.

Pure Python standard-library implementation covering Theorems 1 and 2:
  1. Stabilizer fidelity ceiling F_stab and stabilizer extent xi >= 1 / F_stab:
     - Exact F_stab = 2^{-n}, xi = 2^n on single-center / Laurent (rn >= 2;
       3-qubit CCZ exception F_stab = 9/16, xi = 16/9 for Clifford center phase).
     - Exact Kasami-13 & Welch polar-rank certificate: rank >= n - 5 via
       degree-6 sigma-polynomial root bound -> eta <= 2^{-(n-5)}.
  2. Minimum over all W! qubit orderings of the maximum physical MPS bond
     dimension via the exact 4^k-Pauli reduced-state purity ceiling
       Tr(rho_A^2) <= U_k = (1 - eta) 2^{-k} + eta 2^k,
     minimized over prefix cuts 1 <= k <= floor(W/2) (plus balanced-cut bounds).
  3. Approximate and border fermionic-Gaussian rank lower bound over every
     Jordan-Wigner ordering at any fixed vector error delta in [0, 1):
       r_delta >= (1 - delta^2)^2 * B_p(2W) / (B_p(W) * (1 + (B_p(2W) - 1) * eta)).
  4. Honest parity-code controls (SquareCode, DualCode, SCode, GR(8, n)).
"""

import sys
from fractions import Fraction
from math import comb, cos, gcd, isqrt, ldexp, nextafter, pi, sqrt

from .finite_field import BinaryField, echelon, irreducible_modulus


def _fwht_complex(vec):
    """In-place unnormalized Walsh-Hadamard transform on a list of complex numbers."""
    n = len(vec)
    step = 1
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(i, i + step):
                a, b = vec[j], vec[j + step]
                vec[j] = a + b
                vec[j + step] = a - b
        step <<= 1
    return vec


def exact_phase_stabilizer_fidelity(phases_mod_8, n):
    """Exhaustive floating-point max_{affine + quadratic over Z_4} |<phi | psi>|^2 on n <= 5 qubits.

    Enumerates all affine subspaces A <= F_2^n and all Z_4-quadratic stabilizer phases
    on A (upper-triangular binary matrix for CZ + Z_4 diagonal for Z/S), using FWHT
    over all linear shifts in one sweep per quadratic form.
    """
    if n > 5:
        raise ValueError("exhaustive stabilizer enumeration is intended for n <= 5")
    zeta = [complex(cos(k * pi / 4), __import__("math").sin(k * pi / 4)) for k in range(8)]
    psi = [zeta[p & 7] for p in phases_mod_8]
    q = 1 << n
    best = 0.0
    # Enumerate subspaces by reduced row-echelon bases (k = 0..n)
    subspaces = _all_subspaces(n)
    for basis in subspaces:
        k = len(basis)
        # Map k-bit coordinates to coset offset vectors
        coset_reps = _coset_reps(basis, n)
        span_vecs = [0]
        for b in basis:
            span_vecs += [x ^ b for x in span_vecs]
        num_pairs = k * (k - 1) // 2
        # Quadratic Z_4 phases on F_2^k: pairs in {0, 1} (CZ -> +4 mod 8),
        # diagonal in {0, 1} (S -> +2 mod 8; Z absorbed by FWHT linear characters).
        for qmask in range(1 << num_pairs):
            pair_phase = [0] * (1 << k)
            bit_idx = 0
            for i in range(k):
                for j in range(i + 1, k):
                    if (qmask >> bit_idx) & 1:
                        for u in range(1 << k):
                            if ((u >> i) & 1) and ((u >> j) & 1):
                                pair_phase[u] ^= 4
                    bit_idx += 1
            for smask in range(1 << k):
                for offset in coset_reps:
                    arr = [0j] * (1 << k)
                    for u in range(1 << k):
                        s_bits = (u & smask).bit_count() & 1
                        p = (pair_phase[u] + 2 * s_bits) & 7
                        # Conjugate of stabilizer phase times psi[offset ^ span_vecs[u]]
                        arr[u] = psi[offset ^ span_vecs[u]] * zeta[(-p) & 7]
                    _fwht_complex(arr)
                    peak = max(v.real * v.real + v.imag * v.imag for v in arr)
                    fid = peak / (q * (1 << k))
                    if fid > best:
                        best = fid
    return best


def _all_subspaces(n):
    """Return RREF row bases for all subspaces of F_2^n."""
    result = [()]
    for k in range(1, n + 1):
        # Choose k pivot positions
        from itertools import combinations, product

        for pivots in combinations(range(n), k):
            non_pivots = [c for c in range(n) if c not in pivots]
            # Free entries only strictly below/right of each pivot
            free_slots = [
                [(r, c) for c in non_pivots if c < pivots[r]] for r in range(k)
            ]
            flat = [slot for row in free_slots for slot in row]
            for bits_choice in product((0, 1), repeat=len(flat)):
                rows = [1 << p for p in pivots]
                for (r, c), val in zip(flat, bits_choice):
                    if val:
                        rows[r] |= 1 << c
                result.append(tuple(rows))
    return result


def _coset_reps(basis, n):
    pivots = set(echelon(basis).keys())
    free = [1 << i for i in range(n) if i not in pivots]
    reps = [0]
    for v in free:
        reps += [x ^ v for x in reps]
    return reps


def _polar_rank_at(f, a, d, n, u):
    rows = []
    for i in range(n):
        ei = 1 << i
        row = 0
        for j in range(n):
            ej = 1 << j
            # Third derivative D_u D_{ei} D_{ej} Tr(a x^d) at x = 0
            val = (
                f.pow(u ^ ei ^ ej, d)
                ^ f.pow(u ^ ei, d)
                ^ f.pow(u ^ ej, d)
                ^ f.pow(ei ^ ej, d)
                ^ f.pow(u, d)
                ^ f.pow(ei, d)
                ^ f.pow(ej, d)
            )
            if f.trace(f.mul(a, val)):
                row |= 1 << j
        rows.append(row)
    return len(echelon(rows))


def power_polar_rank(n, d, a=1, modulus=None):
    """Exact exhaustive minimum binary rank of D_u D_h D_w Tr(a x^d) over all u != 0 (n <= 9).

    For larger n, use sample_power_polar_rank to search for sharpness witnesses (upper
    bounds on the minimum) or use the certified sigma-polynomial lower bound n - 5 for
    Welch and Kasami-13 on odd n.
    """
    if n > 9:
        raise ValueError(
            "exhaustive power_polar_rank is restricted to n <= 9; "
            "use sample_power_polar_rank for witnesses or the theorem floor n - 5"
        )
    mod = irreducible_modulus(n) if modulus is None else modulus
    f = BinaryField(mod)
    return min(_polar_rank_at(f, a, d, n, u) for u in range(1, 1 << n))


def sample_power_polar_rank(n, d, a=1, samples=None, modulus=None):
    """Sampled minimum binary polar rank over chosen nonzero directions u.

    Returns an UPPER bound on the true minimum polar rank (useful for sharpness
    witnesses; never a certified lower bound for n > 9).
    """
    mod = irreducible_modulus(n) if modulus is None else modulus
    f = BinaryField(mod)
    if samples is None:
        samples = [u for u in (1, 2, 3, 5, 7, (1 << n) - 1) if 1 <= u < (1 << n)]
    else:
        samples = [u for u in samples if 1 <= u < (1 << n)]
    if not samples:
        raise ValueError("expected at least one nonzero shift direction u in [1, 2^n)")
    return min(_polar_rank_at(f, a, d, n, u) for u in samples)


def unary_stabilizer_extent_bound(n, min_polar_rank):
    """Certified stabilizer fidelity ceiling and extent lower bound from polar rank r.

    From the Lean-verified correlation bound:
      F_stab <= 2^{-n} + (1 - 2^{-n}) * 2^{-r/2}  =>  xi >= 1 / F_stab.
    For Kasami and Welch on odd n, r >= n - 5 unconditionally.
    """
    if type(n) is not int or n < 1:
        raise ValueError("width n must be a positive integer")
    if type(min_polar_rank) is not int or min_polar_rank < 0:
        raise ValueError("min_polar_rank must be a nonnegative integer")
    inv_dim = Fraction(1, 1 << n)
    eta_q = Fraction(1, 1 << min_polar_rank)
    sqrt_eta_upper = _sqrt_fraction_upper(eta_q)
    f_upper_exact = inv_dim + (1 - inv_dim) * sqrt_eta_upper
    extent_lower_exact = Fraction(1) / f_upper_exact
    return {
        "n": n,
        "min_polar_rank": min_polar_rank,
        "fidelity_upper": _safe_float_upper(f_upper_exact),
        "fidelity_upper_exact": f_upper_exact,
        "extent_lower": _safe_float_lower(extent_lower_exact),
        "extent_lower_exact": extent_lower_exact,
    }


def single_center_extent_exact(n, rank):
    """Exact stabilizer fidelity and extent for single-center / Laurent trilinear states."""
    if n == 1 and rank == 1:
        return {"width": 3, "fidelity": Fraction(9, 16), "extent": Fraction(16, 9)}
    return {
        "width": (2 * rank + 1) * n,
        "fidelity": Fraction(1, 1 << n),
        "extent": Fraction(1 << n, 1),
    }


def two_center_extent_exact(n1, r1, n2, r2):
    """Exact product fidelity ceiling and extent lower bound for two-center cubic bridges."""
    c1 = single_center_extent_exact(n1, r1)
    c2 = single_center_extent_exact(n2, r2)
    return {
        "width": c1["width"] + c2["width"],
        "fidelity_upper": c1["fidelity"] * c2["fidelity"],
        "extent_lower": c1["extent"] * c2["extent"],
    }


def binom_ball(W, p):
    """Volume B_p(W) = sum_{j=0}^p C(W, j) of a Hamming ball of radius p."""
    return sum(comb(W, j) for j in range(p + 1))


def _sqrt_fraction(q):
    """Underflow-safe floating-point square root of a nonnegative Fraction."""
    if q < 0:
        raise ValueError("expected nonnegative Fraction")
    if q == 0:
        return 0.0
    # Shift by an even number of bits so the ratio sits near [0.25, 4.0) before sqrt.
    diff = q.numerator.bit_length() - q.denominator.bit_length()
    even_shift = diff & ~1
    if even_shift >= 0:
        scaled = q.numerator / (q.denominator << even_shift)
    else:
        scaled = (q.numerator << (-even_shift)) / q.denominator
    return ldexp(sqrt(scaled), even_shift // 2)


def _sqrt_fraction_upper(q, prec_bits=80):
    """Exact rational upper bound r >= sqrt(q) for nonnegative Fraction q."""
    if q < 0:
        raise ValueError("expected nonnegative Fraction")
    if q == 0:
        return Fraction(0)
    a, b = q.numerator, q.denominator
    diff = a.bit_length() - b.bit_length()
    s = max(0, prec_bits - (diff // 2))
    num = a << (2 * s)
    r = isqrt(num // b)
    if r * r * b < num:
        r += 1
    return Fraction(r, 1 << s)


def _safe_float_upper(q):
    """Certified IEEE-754 upper bound >= exact Fraction q."""
    try:
        v = float(q)
    except OverflowError:
        return float("inf")
    if Fraction(v) < q:
        v = nextafter(v, float("inf"))
    return v


def _safe_float_lower(q):
    """Certified finite IEEE-754 lower bound <= exact nonnegative Fraction q."""
    try:
        v = float(q)
    except OverflowError:
        return sys.float_info.max
    if Fraction(v) > q:
        v = nextafter(v, 0.0)
    return v


def approx_gaussian_rank_lower_bound(W, p, eta, delta, D0=1):
    """Certified approximate fermionic-Gaussian rank lower bound (Theorem 2).

    Valid for every Jordan-Wigner ordering and any vector error delta in [0, 1):
      r_delta >= (1 - delta^2)^2 * B_p(2W) / (B_p(W) * (1 + (B_p(2W) - 1) * eta))
    when D0 = 1 (and B_p(W) * (D0 + B_p(2W) * eta) for general diagonal upper bound D0 >= 1),
    computed with exact rational arithmetic (no floating-point overflow).
    """
    delta_q = delta if isinstance(delta, Fraction) else Fraction(str(delta))
    if not Fraction(0) <= delta_q < Fraction(1):
        raise ValueError("delta must lie in [0, 1)")
    eta_q = eta if isinstance(eta, Fraction) else Fraction(eta)
    if not Fraction(0) <= eta_q <= Fraction(1):
        raise ValueError("eta must lie in [0, 1]")
    d0_q = D0 if isinstance(D0, Fraction) else Fraction(D0)
    if d0_q < Fraction(1):
        raise ValueError("D0 must be at least 1 (Majorana Gram diagonal entries equal 1)")
    M = binom_ball(2 * W, p)
    B = binom_ball(W, p)
    num = (1 - delta_q * delta_q) ** 2 * M
    if d0_q == 1:
        den = B * (1 + (M - 1) * eta_q)
    else:
        den = B * (d0_q + M * eta_q)
    return num / den


def marginal_l1_upper_bound(k, eta):
    """Certified trace-norm distance ceiling ||rho_A - I/2^k||_1 <= min(2(1-2^{-k}), sqrt((4^k-1)*eta))."""
    if type(k) is not int or k < 0:
        raise ValueError("subsystem size k must be a nonnegative integer")
    eta_q = eta if isinstance(eta, Fraction) else Fraction(eta)
    if not Fraction(0) <= eta_q <= Fraction(1):
        raise ValueError("eta must lie in [0, 1]")
    trivial_q = Fraction(2 * ((1 << k) - 1), 1 << k)
    sq_bound = ((1 << (2 * k)) - 1) * eta_q
    if sq_bound >= trivial_q * trivial_q:
        return _safe_float_upper(trivial_q)
    bound_q = min(trivial_q, _sqrt_fraction_upper(sq_bound))
    return _safe_float_upper(bound_q)


def welch_kasami_triple_separation(n, delta=Fraction(1, 2)):
    """Return simultaneous certified lower bounds (extent, exact/approx MPS bond dim,
    balanced-cut bounds, and approx/border Gaussian rank) for Welch
    (d = 2^{(n-1)/2} + 3) and Kasami-13 (d = 13, k = 2) on odd n >= 7.
    """
    if n < 7 or n % 2 == 0:
        raise ValueError("expected odd n >= 7")
    r_floor = n - 5
    eta = Fraction(1, 1 << r_floor)
    res = unified_eta_bounds(n, eta, delta=delta, eps=delta)
    res["n"] = n
    res["polar_rank_floor"] = r_floor
    return res


def unified_eta_bounds(W, eta, *, delta=Fraction(1, 2), eps=Fraction(1, 2), D0=1):
    """Unified resource lower bounds from max_{P != I} |<psi|P|psi>|^2 <= eta.

    Uses the exact 4^k-Pauli reduced-purity bound:
      Tr(rho_A^2) <= U_k = (1 - eta) 2^{-k} + eta 2^k,
    optimizing the prefix cut 1 <= k <= floor(W/2) for maximum physical MPS bond
    dimension across every qubit ordering, while also reporting balanced-cut bounds
    and approximate/border fermionic-Gaussian rank.
    """
    if type(W) is not int or W < 1:
        raise ValueError("width W must be a positive integer")
    eta_q = eta if isinstance(eta, Fraction) else Fraction(eta)
    if not Fraction(0) <= eta_q <= Fraction(1):
        raise ValueError("eta must lie in [0, 1]")
    delta_q = delta if isinstance(delta, Fraction) else Fraction(str(delta))
    eps_q = eps if isinstance(eps, Fraction) else Fraction(str(eps))
    if not Fraction(0) <= delta_q < Fraction(1):
        raise ValueError("delta must lie in [0, 1)")
    if not Fraction(0) <= eps_q < Fraction(1):
        raise ValueError("eps must lie in [0, 1)")

    sqrt_eta_upper = _sqrt_fraction_upper(eta_q)
    inv_dim = Fraction(1, 1 << W)
    f_upper_exact = inv_dim + (1 - inv_dim) * sqrt_eta_upper
    extent_lower_exact = Fraction(1) / f_upper_exact
    f_upper = _safe_float_upper(f_upper_exact)
    extent_lower = _safe_float_lower(extent_lower_exact)

    def purity_ceiling(k):
        dim = 1 << k
        return (1 - eta_q) / dim + eta_q * dim

    if W >= 2:
        cut = min(range(1, W // 2 + 1), key=purity_ceiling)
        purity_upper = min(Fraction(1), purity_ceiling(cut))
        bal_cut = W // 2
        bal_purity_upper = min(Fraction(1), purity_ceiling(bal_cut))
    else:
        cut = 0
        purity_upper = Fraction(1)
        bal_cut = 0
        bal_purity_upper = Fraction(1)

    mps_exact_lower = Fraction(1) / purity_upper
    mps_approx_lower = (1 - eps_q * eps_q) ** 2 / purity_upper
    bal_mps_exact_lower = Fraction(1) / bal_purity_upper
    bal_mps_approx_lower = (1 - eps_q * eps_q) ** 2 / bal_purity_upper
    bal_l1_sq_upper = ((1 << (2 * bal_cut)) - 1) * eta_q
    bal_l1_upper = marginal_l1_upper_bound(bal_cut, eta_q)

    best_p = 0
    g_rank = approx_gaussian_rank_lower_bound(W, 0, eta=eta_q, delta=delta_q, D0=D0)
    for p_cand in range(1, max(1, W // 2) + 1):
        if 2 * p_cand > W:
            break
        val = approx_gaussian_rank_lower_bound(W, p_cand, eta=eta_q, delta=delta_q, D0=D0)
        if val > g_rank:
            best_p, g_rank = p_cand, val
        elif p_cand > best_p + 2 and val < g_rank:
            break
    return {
        "width": W,
        "eta": eta_q,
        "stabilizer_fidelity_upper": f_upper,
        "stabilizer_fidelity_upper_exact": f_upper_exact,
        "stabilizer_extent_lower": extent_lower,
        "stabilizer_extent_lower_exact": extent_lower_exact,
        "optimal_cut": cut,
        "purity_upper_exact": purity_upper,
        "mps_bond_lower": _safe_float_lower(mps_exact_lower),
        "mps_approx_bond_lower": _safe_float_lower(mps_approx_lower),
        "mps_bond_lower_exact": mps_exact_lower,
        "mps_approx_bond_lower_exact": mps_approx_lower,
        "balanced_cut": bal_cut,
        "balanced_purity_upper_exact": bal_purity_upper,
        "balanced_mps_bond_lower": _safe_float_lower(bal_mps_exact_lower),
        "balanced_mps_approx_bond_lower": _safe_float_lower(bal_mps_approx_lower),
        "balanced_l1_squared_upper_exact": bal_l1_sq_upper,
        "balanced_marginal_l1_upper": bal_l1_upper,
        "gaussian_degree_p": best_p,
        "approx_gaussian_rank_lower": _safe_float_lower(g_rank),
        "approx_gaussian_rank_exact": g_rank,
        "delta": float(delta_q),
        "eps": float(eps_q),
    }


def teich8_eta_bound(n, d):
    """Uniform Pauli correlation bound eta(psi) <= (4d - 2)^2 * 2^{-n} for order-8 Teichmuller.

    Valid for every odd d >= 1, n >= 2 * ceil(log2(4d)) = 2 * (4d - 1).bit_length(),
    a != 0 (and b = 0 for d = 1).
    """
    if type(d) is not int or d < 1 or d % 2 == 0:
        raise ValueError("expected odd exponent d >= 1")
    min_n = 2 * (4 * d - 1).bit_length()
    if type(n) is not int or n < min_n:
        raise ValueError(f"order-8 Teichmuller KHC separation requires n >= {min_n} for d={d}")
    return Fraction((4 * d - 2) ** 2, 1 << n)


def x7_eta_bound(n):
    """Uniform Pauli correlation bound eta(psi) <= 16 * 2^{-n} for Tr(a x^7) (n >= 5, a != 0)."""
    if n < 5:
        raise ValueError("expected n >= 5")
    return Fraction(16, 1 << n)


def circulant_grid_minor_rank(n, delta):
    """Exact grid-minor width R(delta) = min_{(u,v) != (0,0), u + v*delta = 0 mod n} max(|u|, |v|).

    For R >= 2, Circ(n; 1, delta) contains the R x R square grid as a subgraph,
    so every arithmetic factor graph with digit jump delta has treewidth >= R.
    """
    delta %= n
    best = n
    best_uv = (n, 0)
    v = 1
    while v < best:
        u = (-v * delta) % n
        if u > n - u:
            u -= n
        m = max(abs(u), v)
        if m < best:
            best = m
            best_uv = (u, v)
        v += 1
    return best, best_uv


def square_code_control_upper_bound(defect_rank):
    """Honest control upper bound for SquareCode: chi, xi <= 2^h."""
    return {"defect_rank": defect_rank, "stabilizer_rank_upper": 1 << defect_rank}


def product_t_control_exact(m, extra_parities=0):
    """Honest control bounds for T-layer + e extra parity T gates."""
    f_t = cos(pi / 8.0) ** 2
    return {
        "m": m,
        "extra_parities": extra_parities,
        "fidelity_lower": f_t ** (m + extra_parities),
        "fidelity_upper": f_t ** max(0, m - extra_parities),
    }
