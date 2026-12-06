#!/usr/bin/env python3
"""Extended Welch polynomial-regime benchmark (n = 5..61).

Measures exact folded-carry setup, 2-term mod-4 exact signed query, and 1-bit zero-slack
(J = h + 1) exact Born sampling times against the streaming zero-RAM C++17 -O3 direct
summation oracle (verified bit-for-bit through n = 31, i.e., 2.15 x 10^9 field elements)
and continues into the post-enumeration polynomial regime through n = 61 (2.31 x 10^18
field elements and Artin-Schreier curve genus 536,870,913) with exact Welch AB spectrum
and multiplicative-covariance consistency checks.
"""

import argparse
import json
from pathlib import Path
import platform
import random
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import folded_carries as fc
from folded_carries.finite_field import inverse, irreducible_modulus, matvec


def median(xs):
    return float(statistics.median(xs))


def p90(xs):
    s = sorted(xs)
    idx = min(len(s) - 1, max(0, int(0.9 * len(s) + 0.999999) - 1))
    return float(s[idx])


def run_welch_row(n, a, *, direct_max_n=31, n_samples=5, seed_base=503068):
    mod = irreducible_modulus(n)
    d = (1 << ((n - 1) // 2)) + 3
    genus = (d - 1) // 2
    ab_mag = 1 << ((n + 1) // 2)

    # Measure signed (J = h + 2, 2-term mod-4) setup
    setup_runs = 3 if n <= 35 else 1
    setup_times = []
    model = None
    for _ in range(setup_runs):
        t0 = time.perf_counter()
        model = fc.FoldedPower(mod, a, "Welch", welch_mod4=True)
        setup_times.append((time.perf_counter() - t0) * 1e3)
    setup_ms = median(setup_times)

    # Measure zero-slack (J = h + 1, 1-bit support) setup
    t0 = time.perf_counter()
    sup_eng = model.support_engine()
    sup_setup_ms = (time.perf_counter() - t0) * 1e3

    # Fixed physical test labels (deterministic, non-zero + zero)
    y_target = 5
    rng_lbl = random.Random(seed_base + 17 * n + a)
    warm_labels = [rng_lbl.getrandbits(n) for _ in range(3)]

    # Cold / targeted exact signed query
    query_runs = 3 if n <= 41 else 1
    q_times = []
    w_target = None
    for _ in range(query_runs):
        t0 = time.perf_counter()
        w_target = model.walsh(y_target)
        q_times.append((time.perf_counter() - t0) * 1e3)
    query_ms = median(q_times)
    assert w_target in (0, ab_mag, -ab_mag), f"Welch n={n} value outside AB spectrum: {w_target}"

    # Zero-slack 1-bit support query timing & consistency check
    t0 = time.perf_counter()
    nz_target = model.support_nonzero(y_target)
    sup_query_ms = (time.perf_counter() - t0) * 1e3
    assert nz_target == (w_target != 0)

    # Warm query median across 3 uniform physical labels
    warm_times = []
    for y in warm_labels:
        t0 = time.perf_counter()
        wy = model.walsh(y)
        warm_times.append((time.perf_counter() - t0) * 1e3)
        assert wy in (0, ab_mag, -ab_mag)
        assert model.support_nonzero(y) == (wy != 0)
    warm_ms = median(warm_times)

    # Permutation check: W_n(a, 0) = 0
    assert model.walsh(0) == 0
    assert not model.support_nonzero(0)

    # Complete exact Born samples using zero-slack 1-bit J = h + 1 sampler (fixed seeds)
    sample_times = []
    proposals_list = []
    sampled_words = []
    for j in range(n_samples):
        rng_s = random.Random(seed_base + 101 * j + 1009 * n + a)
        props = 0

        def counting_sample():
            nonlocal props
            while True:
                props += 1
                y = rng_s.getrandbits(n)
                if model.support_nonzero(y):
                    return y

        t0 = time.perf_counter()
        word = counting_sample()
        sample_times.append((time.perf_counter() - t0) * 1e3)
        proposals_list.append(props)
        sampled_words.append(word)
    # Cross-check sampled word with full exact signed evaluator
    assert abs(model.walsh(sampled_words[0])) == ab_mag

    # Independent verification:
    # - For n <= direct_max_n: exact streaming C++17 -O3 brute-force match on y_target
    # - For n > direct_max_n: exact multiplicative covariance W(a c^d, c beta) = W(a, beta)
    direct_ms = None
    verification_mode = None
    if n <= direct_max_n:
        d_runs = 3 if n <= 25 else 1
        d_times = []
        w_dir = None
        for _ in range(d_runs):
            t0 = time.perf_counter()
            w_dir = fc.direct_power_walsh(model.field, a, d, y_target)
            d_times.append((time.perf_counter() - t0) * 1e3)
        assert w_dir == w_target, f"Direct mismatch at n={n} a={a}: dp={w_target} vs dir={w_dir}"
        direct_ms = median(d_times)
        verification_mode = "exact_direct_cpp_o3"
    else:
        c = ((1 << (n - 3)) | 0x13579) & ((1 << n) - 1)
        if c == 0:
            c = 3
        cd = model.field.pow(c, d)
        a_cov = model.field.mul(a, cd)
        for y_check in (y_target, sampled_words[0]):
            beta = matvec(model.dual, y_check)
            beta_cov = model.field.mul(beta, c)
            w_orig = model.walsh(y_check)
            w_cov = model.walsh_pair(a_cov, beta_cov)
            assert w_orig == w_cov, f"Covariance mismatch at n={n}: {w_orig} != {w_cov}"
        verification_mode = "ab_spectrum_plus_covariance"

    sep = fc.welch_kasami_triple_separation(n, delta=0.5) if n >= 7 else None
    if sep is not None:
        from fractions import Fraction
        sep = {
            k: (str(v) if isinstance(v, Fraction) else v)
            for k, v in sep.items()
        }
    row = {
        "n": n,
        "a": a,
        "modulus": mod,
        "d": d,
        "genus": genus,
        "field_size": 1 << n,
        "J": model.engine.J,
        "guard_bits_L": model.engine.ring.p,
        "starts": model.engine.stats["starts"],
        "live_states": model.engine.stats["live_states"],
        "live_edges": model.engine.stats["live_edges"],
        "support_J": sup_eng.J,
        "support_guard_bits_L": sup_eng.ring.p,
        "support_starts": sup_eng.stats["starts"],
        "support_live_states": sup_eng.stats["live_states"],
        "support_live_edges": sup_eng.stats["live_edges"],
        "setup_ms": round(setup_ms, 3),
        "query_ms": round(query_ms, 3),
        "setup_plus_query_ms": round(setup_ms + query_ms, 3),
        "warm_ms": round(warm_ms, 3),
        "support_setup_ms": round(sup_setup_ms, 3),
        "support_query_ms": round(sup_query_ms, 3),
        "sample_p50_ms": round(median(sample_times), 3),
        "sample_p90_ms": round(p90(sample_times), 3),
        "mean_proposals": round(sum(proposals_list) / len(proposals_list), 2),
        "direct_cpp_ms": round(direct_ms, 3) if direct_ms is not None else None,
        "walsh_y5": w_target,
        "verification": verification_mode,
        "separation_delta_0p5": sep,
    }
    return row


def main():
    parser = argparse.ArgumentParser(description="Run extended Welch polynomial-regime benchmark.")
    parser.add_argument("--max-n", type=int, default=61, help="Maximum odd degree n (default: 61).")
    parser.add_argument("--direct-max-n", type=int, default=31, help="Max n for direct C++ oracle (default: 31).")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "welch_scaling.json")
    args = parser.parse_args()

    degrees = list(range(5, args.max_n + 1, 2))
    rows = []
    print(
        f"{'n':>3} {'a':>2} {'d':>9} {'genus':>8} {'edges':>8} "
        f"{'setup ms':>10} {'query ms':>9} {'tot ms':>10} {'samp p50':>9} {'dir C++':>10} {'verify'}"
    )
    for n in degrees:
        # Run generic a=3 for every n, and scalar a=1 for n <= 35 (or all n)
        for a in (1, 3):
            row = run_welch_row(n, a, direct_max_n=args.direct_max_n)
            rows.append(row)
            d_str = f"{row['direct_cpp_ms']:.2f}" if row["direct_cpp_ms"] is not None else "—"
            print(
                f"{n:>3} {a:>2} {row['d']:>9} {row['genus']:>8} {row['live_edges']:>8} "
                f"{row['setup_ms']:>10.2f} {row['query_ms']:>9.2f} {row['setup_plus_query_ms']:>10.2f} "
                f"{row['sample_p50_ms']:>9.2f} {d_str:>10} {row['verification']}",
                flush=True,
            )

    payload = {
        "host": {
            "platform": platform.platform(),
            "python": platform.python_version(),
            "processor": platform.processor(),
            "native_kernel": fc.native_library() is not None,
        },
        "degrees": degrees,
        "direct_max_n": args.direct_max_n,
        "rows": rows,
    }
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {len(rows)} benchmark rows to {args.out}")


if __name__ == "__main__":
    main()
