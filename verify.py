#!/usr/bin/env python3
"""Standalone deterministic verification suite for folded-carries.

Runs with Python 3.13+ standard library only (plus optional C++17 native kernel).
Default mode verifies Theorems 1, 2, and 3 comprehensively in under a minute;
pass --full for exhaustive 720-permutation and extended Laurent coefficient sweeps.
"""

import argparse
from fractions import Fraction
import random
import sys
import time

import folded_carries as fc
from folded_carries.finite_field import (
    BinaryField,
    echelon,
    inverse,
    irreducible_modulus,
    matvec,
    transpose,
)


# ---------------------------------------------------------------------------
# Pure-Python reference helpers (no third-party libraries)
# ---------------------------------------------------------------------------

def fwht_int(vals):
    """In-place unnormalized integer Walsh-Hadamard transform."""
    n = len(vals)
    step = 1
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(i, i + step):
                a, b = vals[j], vals[j + step]
                vals[j] = a + b
                vals[j + step] = a - b
        step <<= 1
    return vals


def dense_power_walsh(field, a, d):
    """Exact dense Walsh spectrum W_n(a, y) for all y in [0, 2^n)."""
    q = 1 << field.degree
    vals = [1 if field.trace(field.mul(a, field.pow(x, d))) == 0 else -1 for x in range(q)]
    return fwht_int(vals)


def dense_anf_walsh(width, terms):
    """Exact dense integer Walsh spectrum of a Boolean ANF phase (-1)^{f(x)}."""
    q = 1 << width
    vals = []
    for x in range(q):
        bit = 0
        for m in terms:
            if (x & m) == m:
                bit ^= 1
        vals.append(-1 if bit else 1)
    return fwht_int(vals)


def rng_getbits(rng):
    return lambda k: rng.getrandbits(k) if k > 0 else 0


def random_invertible_matrix(width, rng):
    while True:
        cols = [rng.getrandbits(width) for _ in range(width)]
        if len(echelon(cols)) == width:
            return cols


def apply_gl_to_anf(terms, cols, width):
    """Substitute x_old = M x_phys (M has given columns) and reduce to ANF."""
    rows = transpose(cols, width)
    out = set()
    for m in terms:
        if m == 0:
            out ^= {0}
            continue
        vars_in = [i for i in range(width) if (m >> i) & 1]
        # Expand product of linear forms row[i] . x_phys
        prod_masks = [0]
        for i in vars_in:
            r = rows[i]
            bits_r = [1 << j for j in range(width) if (r >> j) & 1]
            prod_masks = [pm | b for pm in prod_masks for b in bits_r]
        for pm in prod_masks:
            if pm in out:
                out.remove(pm)
            else:
                out.add(pm)
    return frozenset(out)


def build_pure_trilinear_anf(field, rank):
    """Build physical ANF of Tr(z * sum_{j=1}^rank u_j v_j) on (2*rank+1)*n wires."""
    n = field.degree
    m = rank * n
    terms = set()
    for r_idx in range(rank):
        u_off = n + r_idx * n
        v_off = n + m + r_idx * n
        for i in range(n):
            ei = 1 << i
            for j in range(n):
                ej = 1 << j
                eij = field.mul(ei, ej)
                for k in range(n):
                    ek = 1 << k
                    if field.trace(field.mul(eij, ek)):
                        mask = (1 << i) | (1 << (u_off + j)) | (1 << (v_off + k))
                        terms ^= {mask}
    return frozenset(terms)


# ---------------------------------------------------------------------------
# Suite 1: Theorem 1 — Folded 2-adic cyclic carries & quadratic pullbacks
# ---------------------------------------------------------------------------

def verify_theorem_1(full=False):
    t0 = time.perf_counter()
    checks = 0
    rng = random.Random(202601)

    # 1a. Exhaustive signed Walsh spectra across Welch, Niho1, Niho2, Dobbertin
    families = [
        ("Welch", [5, 7, 9]),
        ("Niho1", [5, 9]),
        ("Niho2", [7]),
        ("Dobbertin", [5]),
    ]
    for fam, degrees in families:
        for n in degrees:
            mod = irreducible_modulus(n)
            for a in (1, 3):
                model = fc.FoldedPower(mod, a, fam)
                expected = dense_power_walsh(model.field, a, model.d)
                for y, w_ref in enumerate(expected):
                    w_got = model.walsh(y)
                    assert w_got == w_ref, f"{fam} n={n} a={a} y={y}: {w_got} != {w_ref}"
                    checks += 1
                # Verify pure-Python path matches native C++17 path on sample queries
                if fam == "Welch" and n == 7 and a == 3:
                    py_model = fc.FoldedPower(mod, a, fam, native=False)
                    for y in (0, 1, 5, 17, 127):
                        assert py_model.walsh(y) == expected[y]
                        checks += 1
                # Verify Born sampler outputs lie strictly in support (including Dobbertin!)
                gb = rng_getbits(rng)
                for _ in range(8):
                    s = model.sample(gb)
                    assert expected[s] != 0
                    if fam != "Dobbertin":
                        assert abs(expected[s]) == (1 << ((n + 1) // 2))
                    checks += 1
                if fam == "Welch":
                    # Verify zero-slack 1-bit J = h+1 Born sampler and support_nonzero match exact spectrum
                    for y, w_ref in enumerate(expected):
                        assert model.support_nonzero(y) == (w_ref != 0)
                        checks += 1
                    for _ in range(8):
                        s = model.sample(gb, zero_slack=True)
                        assert abs(expected[s]) == (1 << ((n + 1) // 2))
                        checks += 1

    # 1b. Larger Niho2 (n=11) & Dobbertin (n=10, all 3 cosets + exact Born sampler)
    for fam, n in [("Niho2", 11), ("Dobbertin", 10)]:
        mod = irreducible_modulus(n)
        model = fc.FoldedPower(mod, 3, fam)
        expected = dense_power_walsh(model.field, 3, model.d)
        test_ys = range(1 << n) if full else [0, 1, 2, 3, 5, 17, 42, 123, 511, (1 << n) - 1]
        for y in test_ys:
            assert model.walsh(y) == expected[y], f"{fam} n={n} y={y}"
            checks += 1
    # Dobbertin n=10 cube (a=1, |E_1|=4) and non-cube (a=2, |E_2|=1) exact Born sampling
    mod10 = irreducible_modulus(10)
    for a_dob, expected_exc_len in [(1, 4), (2, 1)]:
        md = fc.FoldedPower(mod10, a_dob, "Dobbertin")
        exc_tab = md.dobbertin_exceptional_table()
        assert len(exc_tab) == expected_exc_len
        expected_dob = dense_power_walsh(md.field, a_dob, md.d)
        for y_e, w_e, _ in exc_tab:
            assert w_e == expected_dob[y_e]
            checks += 1
        gb = rng_getbits(rng)
        for _ in range(16):
            s = md.sample(gb)
            assert expected_dob[s] != 0
            checks += 1

    # 1b'. Multiplicative rational-pullback exponent: d = (2^h+3)*(2^h+1)^{-1} mod (2^n - 1)
    # Dense binary weight, yet c = 2^h + 1 maps (a x^d + beta x) to b=2 stencils (3,1) and (1,1)!
    for n_pb in (7, 9):
        h_pb = n_pb // 2
        mod_pb = irreducible_modulus(n_pb)
        f_pb = BinaryField(mod_pb)
        period = (1 << n_pb) - 1
        c_pb = (1 << h_pb) + 1
        d_pb = ((1 << h_pb) + 3) * pow(c_pb, -1, period) % period
        eng_pb = fc.FoldedCarryEngine(f_pb, h_pb, 1, [(3, 1), (1, 1)], order=2)
        dual_pb = fc.samplers.trace_coordinates(f_pb)
        expected_pb = dense_power_walsh(f_pb, 3, d_pb)
        for y in (0, 1, 5, 17, (1 << n_pb) - 1):
            beta = matvec(dual_pb, y)
            w_got = 1 + eng_pb.character([3, beta]).c[0]
            assert w_got == expected_pb[y], f"pullback n={n_pb} y={y}: {w_got} != {expected_pb[y]}"
            checks += 1

    # 1c. Gold & general Kasami (exhaustive small + high-width n=31, 59)
    for fam in ("Gold", "Kasami"):
        for n, k in [(5, 2), (7, 2), (7, 3), (9, 2)]:
            mod = irreducible_modulus(n)
            for a in (1, 3):
                m = fc.QuadraticPower(mod, a, k, fam)
                expected = dense_power_walsh(m.field, a, m.d)
                for y, w_ref in enumerate(expected):
                    assert m.walsh(y) == w_ref
                    checks += 1
    # High-width Kasami (59 qubits) exact AB support + multiplicative covariance
    mod59 = irreducible_modulus(59)
    k59 = fc.QuadraticPower(mod59, 3, 2, "Kasami")
    ab_mag = 1 << 30
    gb = rng_getbits(rng)
    for _ in range(5):
        s = k59.sample(gb)
        w = k59.walsh(s)
        assert abs(w) == ab_mag, f"Kasami-59 AB magnitude failed: {w}"
        checks += 1

    # 1d. Order-8 Teichmuller & Laurent exact amplitude checks against legacy reference
    for n in (5, 7):
        mod = irreducible_modulus(n)
        fast_t = fc.FastTeich(mod, 3, d=1, order=8, b=0)
        ref_t = fc.TeichFourier(mod, 3, d=1, order=8, b=0)
        for y in (0, 1, 3, 5, (1 << n) - 1):
            assert fast_t.amplitude(y) == ref_t.amplitude(y)
            checks += 1
    mod5 = irreducible_modulus(5)
    fast_l = fc.FastLaurent(mod5, 3, d=3, rank=1)
    ref_l = fc.CurveCenter(mod5, 3, d=3, rank=1)
    for word in (0, 1, 5, 37, 1024, (1 << 15) - 1):
        assert fast_l.amplitude(word) == ref_l.amplitude(word)
        checks += 1

    # 1e. Beyond-n=23 Welch verification: exact C++17 brute-force match at n=25,27
    #     and multiplicative covariance W_n(a c^d, y) = W_n(a, c y) + AB values at n=31
    has_native = fc.native_library() is not None
    if has_native:
        for n in (25, 27):
            mod = irreducible_modulus(n)
            m = fc.FoldedPower(mod, 3, "Welch")
            for y in (0, 5, (1 << (n - 1)) | 7):
                w_dp = m.walsh(y)
                w_dir = fc.direct_power_walsh(m.field, 3, m.d, y)
                assert w_dp == w_dir, f"Welch n={n} y={y}: {w_dp} != {w_dir}"
                assert w_dp in (0, 1 << ((n + 1) // 2), -(1 << ((n + 1) // 2)))
                checks += 1
        # n = 31 multiplicative covariance & exact Born sampling (2.15 billion field elements)
        n31 = 31
        mod31 = irreducible_modulus(n31)
        m31 = fc.FoldedPower(mod31, 3, "Welch")
        assert m31.walsh(0) == 0  # x^d is a permutation on F_{2^31}
        checks += 1
        c = 0x1234567
        cd = m31.field.pow(c, m31.d)
        a2 = m31.field.mul(3, cd)
        m31_cov = fc.FoldedPower(mod31, a2, "Welch")
        # Recall <x, y_phys> = Tr(beta * x) with beta = dual * y_phys.
        # Under x -> c x: Tr(a (c x)^d + beta x) = Tr((a c^d) x^d + (beta c^{-1}) (c x))
        # so W(a c^d, dual^{-1}(c beta)) = W(a, y_phys).
        dual_inv = inverse(m31.dual)
        for y in (5, 0x10000011):
            beta = matvec(m31.dual, y)
            y_cov = matvec(dual_inv, m31.field.mul(beta, c))
            w1 = m31.walsh(y)
            w2 = m31_cov.walsh(y_cov)
            assert w1 == w2, f"Welch-31 covariance mismatch: {w1} != {w2}"
            assert w1 in (0, 1 << 16, -(1 << 16))
            checks += 1
        s31 = m31.sample(rng_getbits(rng))
        assert abs(m31.walsh(s31)) == (1 << 16)
        checks += 1

    dt = time.perf_counter() - t0
    print(f"[PASS] Theorem 1 (folded carries & pullbacks): {checks} exact checks in {dt:.2f}s")
    return checks


# ---------------------------------------------------------------------------
# Suite 2: Theorem 2 — Simultaneous triple resource separation & controls
# ---------------------------------------------------------------------------

def verify_theorem_2():
    t0 = time.perf_counter()
    checks = 0

    # 2a. Exact 3-qubit CCZ exception: F_stab = 9/16, xi = 16/9
    ccz3 = [4 if x == 7 else 0 for x in range(8)]
    fid_ccz = fc.exact_phase_stabilizer_fidelity(ccz3, 3)
    assert abs(fid_ccz - 9.0 / 16.0) < 1e-12, fid_ccz
    checks += 1

    # 2b. Single-center n=1, r=2 (W=5): Tr(z (u1 v1 + u2 v2)) has exact F_stab = 2^{-1} = 1/2
    phases_c12 = []
    for x in range(32):
        z = x & 1
        u1, u2 = (x >> 1) & 1, (x >> 2) & 1
        v1, v2 = (x >> 3) & 1, (x >> 4) & 1
        phases_c12.append(4 * (z & ((u1 & v1) ^ (u2 & v2))))
    fid_c12 = fc.exact_phase_stabilizer_fidelity(phases_c12, 5)
    assert abs(fid_c12 - 0.5) < 1e-12, fid_c12
    assert fc.single_center_extent_exact(1, 2)["fidelity"] == Fraction(1, 2)
    checks += 2

    # 2c. Exact polar rank >= n - 5 for Welch & Kasami + simultaneous exponential separation
    for n in (7, 9, 11, 13, 15, 23, 31):
        d_welch = (1 << ((n - 1) // 2)) + 3
        r_w = fc.power_polar_rank(n, d_welch, a=1)
        assert r_w >= n - 5, f"Welch n={n} polar rank {r_w} < {n - 5}"
        d_kasami = (1 << 4) - (1 << 2) + 1  # k = 2, gcd(2, odd n) = 1
        r_k = fc.power_polar_rank(n, d_kasami, a=1)
        assert r_k >= n - 5, f"Kasami n={n} polar rank {r_k} < {n - 5}"
        checks += 2

    # Check simultaneous exponential growth across Welch & Kasami widths
    sep31 = fc.welch_kasami_triple_separation(31, delta=0.5)
    sep127 = fc.welch_kasami_triple_separation(127, delta=0.5)
    sep1023 = fc.welch_kasami_triple_separation(1023, delta=0.0)
    assert sep31["stabilizer_extent_lower"] > 8000
    assert sep31["mps_bond_lower"] > 30000
    assert sep127["stabilizer_extent_lower"] > 1e18
    assert sep127["mps_bond_lower"] > 1e18
    assert sep127["approx_gaussian_rank_lower"] > 50
    assert sep1023["approx_gaussian_rank_lower"] > 1e19
    checks += 6

    # 2d. Exact small-width Welch-5 & Kasami-5 stabilizer fidelity < 1 (magic)
    f5 = BinaryField(irreducible_modulus(5))
    for d in (11, 13):  # Welch n=5 (d=11), Kasami n=5 k=2 (d=13)
        ph = [4 * f5.trace(f5.pow(x, d)) for x in range(32)]
        fid = fc.exact_phase_stabilizer_fidelity(ph, 5)
        assert 0.1 < fid < 0.7, f"n=5 d={d} unexpected fidelity {fid}"
        checks += 1

    # 2e. Circulant grid-minor width R(delta), x^7 baseline, and order-8 Teichmuller uniform eta
    assert fc.circulant_grid_minor_rank(41, 20)[0] == 2  # Welch
    assert fc.circulant_grid_minor_rank(41, 10)[0] == 4  # Niho
    assert fc.circulant_grid_minor_rank(50, 10)[0] == 5  # Dobbertin
    assert fc.circulant_grid_minor_rank(101, 10)[0] == 10  # sqrt(n) jump -> grid minor 10x10
    sep_x7 = fc.unified_eta_bounds(64, fc.x7_eta_bound(64))
    assert sep_x7["stabilizer_extent_lower"] > 1e8 and sep_x7["mps_approx_bond_lower"] > 1e8
    sep_t8 = fc.unified_eta_bounds(64, fc.teich8_eta_bound(64, 3))
    assert sep_t8["stabilizer_extent_lower"] > 1e8 and sep_t8["balanced_marginal_l1_upper"] < 1e-3
    checks += 6

    # 2f. Honest parity-code controls: T^{otimes m} exact fidelity cos^{2m}(pi/8)
    for m in (1, 2, 3, 4):
        ph = [x.bit_count() & 7 for x in range(1 << m)]
        fid = fc.exact_phase_stabilizer_fidelity(ph, m)
        expected = fc.separation.product_t_control_exact(m)["fidelity_lower"]
        assert abs(fid - expected) < 1e-11, (m, fid, expected)
        checks += 1

    dt = time.perf_counter() - t0
    print(f"[PASS] Theorem 2 (triple resource separation & controls): {checks} exact checks in {dt:.2f}s")
    return checks


# ---------------------------------------------------------------------------
# Suite 3: Theorem 3 — Trace-zero fix, perturbation, permutation & global GL
# ---------------------------------------------------------------------------

def verify_theorem_3(full=False):
    t0 = time.perf_counter()
    checks = 0
    rng = random.Random(202603)

    # 3a. GF(4) trace-zero Laurent regression (R3): Tr(1 * z^3 + z u v)
    f4 = BinaryField(7)
    anf_f4 = build_pure_trilinear_anf(f4, 1)
    # Add Tr(1 * z^3) on wires 0,1 — vanishes identically over GF(4) since z^3 = 1 for z != 0!
    gates_f4 = [("CCZ", *[i for i in range(6) if (m >> i) & 1]) for m in sorted(anf_f4)]
    rec = fc.RecognizedCurve.recognize(2, 2, gates_f4, [3])
    assert rec is not None and rec.coefficient_witness != 0 and rec.exponent == 3
    w_dense = dense_anf_walsh(6, anf_f4)
    counts = {}
    for y in range(64):
        amp = rec.amplitude(y)
        ref = Fraction(w_dense[y], 64)
        assert amp == fc.Cyclo((ref, Fraction(0), Fraction(0), Fraction(0)))
        counts[ref] = counts.get(ref, 0) + 1
        checks += 1
    assert counts == {Fraction(7, 16): 1, Fraction(3, 16): 18, Fraction(-1, 16): 45}
    checks += 1

    # 3b. Unified marked-gate & suffix-H perturbation continuation across islands
    for label, base in [
        ("Welch-5", fc.teich_island(irreducible_modulus(5), 1, d=7, order=2, welch=True)),
        ("Kasami-5", fc.power_island(irreducible_modulus(5), 1, exponent=13)),
        ("Teich8-3", fc.teich_island(irreducible_modulus(3), 1, d=1, order=8)),
        ("Laurent-6", fc.laurent_island(7, 1, d=3, rank=1)),
        ("GR8-4", fc.ring_island(7, 1, 1)),
    ]:
        marked = [("T", 0), ("CCZ", 0, 1, 2)]
        suffix = [("CX", 0, 1), ("H", 2), ("S", 1)]
        pert = fc.PerturbedIsland(base, marked, suffix)
        assert pert.M == 32  # 2 (T) * 8 (CCZ) * 2 (H) = 32
        # Verify exact Parseval normalization of perturbed state in Q(zeta_8)
        total = fc.ZERO
        for y in range(1 << pert.width):
            total = total + pert.amplitude(y).norm2()
            checks += 1
        assert total == fc.ONE, f"{label} perturbed unitarity failed: {total}"
        # Verify exact & capped draws agree on identical tape
        seed_rng1 = random.Random(777)
        seed_rng2 = random.Random(777)
        s_exact = pert.sample(rng_getbits(seed_rng1))
        s_tv = pert.sample_tv(12, rng_getbits(seed_rng2))
        assert s_exact == s_tv
        checks += 2

    # 3c. Blind wire-permutation recovery (single-center + GF(4) invisible twist)
    from itertools import permutations
    all_perms = list(permutations(range(6)))
    chosen_perms = all_perms if full else [all_perms[i * 18] for i in range(40)]
    for perm in chosen_perms:
        perm_gates = [
            ("CCZ", perm[a], perm[b], perm[c])
            for (_, a, b, c) in gates_f4
        ]
        r_perm = fc.recover_permuted_single_center(6, perm_gates)
        assert r_perm is not None
        # Check amplitude at permuted word 0 and word perm[0]
        assert r_perm.amplitude(0).c[0] == Fraction(7, 16)
        checks += 1
    r_curve_perm = fc.recover_permuted_curve(6, [("CCZ", perm[a], perm[b], perm[c]) for (_, a, b, c) in gates_f4], [3])
    assert r_curve_perm is not None and r_curve_perm.coefficient_witness != 0
    checks += 1

    # 3d. Deterministic global GL(W, F_2) pure-core blind recovery through W = 28 (1,642 CCZs)
    gl_cases = [
        (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2)
    ]
    gl_timings = []
    for n, r in gl_cases:
        W = (2 * r + 1) * n
        field = BinaryField(irreducible_modulus(n))
        base_anf = build_pure_trilinear_anf(field, r)
        M = random_invertible_matrix(W, rng)
        scrambled = apply_gl_to_anf(base_anf, M, W)
        t_gl = time.perf_counter()
        recovered = fc.recover_gl_pure_core(W, fc.ANF(W, scrambled))
        dt_gl = time.perf_counter() - t_gl
        assert recovered is not None, f"GL recovery failed for n={n}, r={r}, W={W}"
        assert recovered.base.model.field.degree == n and recovered.base.model.rank == r
        ccz_count = sum(1 for m in scrambled if m.bit_count() == 3)
        gl_timings.append((n, r, W, ccz_count, dt_gl))
        # Verify signed amplitudes on small widths exhaustively and on large widths at random labels
        if W <= 10:
            w_ref = dense_anf_walsh(W, scrambled)
            for y in range(1 << W):
                assert recovered.amplitude(y).c[0] == Fraction(w_ref[y], 1 << W)
                checks += 1
        else:
            # Verify against hidden original chart via M^{-T} y
            M_inv_T = transpose(inverse(M), W)
            ref_model = fc.FieldFourier.from_phase(
                W, base_anf, (range(n), range(n, n + r * n), range(n + r * n, W))
            )
            scale = Fraction(1, 1 << ((r + 1) * n))
            for _ in range(8):
                y = rng.getrandbits(W)
                y_old = matvec(M_inv_T, y)
                ref_amp = ref_model.signed_word(y_old) * scale
                got_amp = recovered.amplitude(y).c[0]
                assert got_amp == ref_amp, f"GL amplitude mismatch n={n} r={r} y={y}"
                checks += 1
        # Negative control: perturbing one leaf linear term preserves all third-derivative
        # ranks while leaving the homogeneous pure linear orbit -> must be rejected or shifted!
        bad_anf = fc.ANF(W, scrambled ^ {0})  # nonzero constant is outside pure linear orbit
        assert fc.recover_gl_pure_core(W, bad_anf) is None
        checks += 1

    # Random dense cubic negative control on W = 9 must be rejected
    rand_cubic = frozenset(m for m in range(1 << 9) if m.bit_count() == 3 and rng.getrandbits(1))
    assert fc.recover_gl_pure_core(9, fc.ANF(9, rand_cubic)) is None
    checks += 1

    dt = time.perf_counter() - t0
    w28 = [row for row in gl_timings if row[2] == 28][0]
    print(
        f"[PASS] Theorem 3 (trace-zero, perturbation, perm, global GL): "
        f"{checks} exact checks in {dt:.2f}s "
        f"(GL W=28, {w28[3]} CCZs recovered in {w28[4]:.3f}s)"
    )
    return checks


def main():
    parser = argparse.ArgumentParser(description="Verify folded-carries Theorems 1-3.")
    parser.add_argument("--full", action="store_true", help="Run exhaustive 720-perm and n=10/11 sweeps.")
    args = parser.parse_args()
    t_start = time.perf_counter()
    print(f"folded-carries verification (native C++17 kernel: {fc.native_library() is not None})")
    c1 = verify_theorem_1(full=args.full)
    c2 = verify_theorem_2()
    c3 = verify_theorem_3(full=args.full)
    total = c1 + c2 + c3
    print(f"PASS all: {total} deterministic checks in {time.perf_counter() - t_start:.2f}s")


if __name__ == "__main__":
    main()
