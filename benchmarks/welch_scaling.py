#!/usr/bin/env python3
"""Extended Welch polynomial-regime benchmark (n = 5..61) under one uniform uncached protocol.

For every odd width n in 5..61 and coefficients a in {1, 3}:
  1. Cold signed setup + first uncached signed query at y = 5 measured end-to-end on a fresh model.
  2. Fresh post-setup signed query median & p90 over 5 distinct uncached physical labels.
  3. Support setup (zero-slack J = h + 1 graph) and exact Born sampling median & p90 over 21 seeded draws.
  4. Independent streaming C++17 -O3 direct summation verification bit-for-bit through n = 31,
     followed by AB-spectrum, support-agreement, and multiplicative-covariance checks through n = 61.
  5. Reproducible full-spectrum dense FWHT vs. pointwise folded evaluation comparison at n = 5, 7, 9, 11.
"""

import argparse
from fractions import Fraction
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
from folded_carries.finite_field import irreducible_modulus, matvec


def median(xs):
    return float(statistics.median(xs))


def p90(xs):
    s = sorted(xs)
    idx = min(len(s) - 1, max(0, int(0.9 * len(s) + 0.999999) - 1))
    return float(s[idx])


def _fwht_inplace(vec):
    n = len(vec)
    h = 1
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = vec[j]
                v = vec[j + h]
                vec[j] = u + v
                vec[j + h] = u - v
        h = step
    return vec


def run_fwht_small_n(widths=(5, 7, 9, 11)):
    """Compare one dense FWHT against evaluating all 2^n labels via folded carries."""
    records = []
    for n in widths:
        mod = irreducible_modulus(n)
        d = (1 << ((n - 1) // 2)) + 3
        size = 1 << n
        for a in (1, 3):
            model = fc.FoldedPower(mod, a, "Welch", welch_mod4=True)
            f = model.field

            # Dense FWHT (including phase-array construction)
            t0 = time.perf_counter()
            arr = [1] * size
            for x in range(1, size):
                if f.trace(f.mul(a, f.pow(x, d))):
                    arr[x] = -1
            _fwht_inplace(arr)
            fwht_ms = (time.perf_counter() - t0) * 1e3

            # Pointwise folded evaluation over all 2^n labels (post-setup)
            t0 = time.perf_counter()
            folded_vals = [model.walsh(y) for y in range(size)]
            all_pointwise_ms = (time.perf_counter() - t0) * 1e3

            assert folded_vals == arr, f"FWHT mismatch at n={n}, a={a}"
            records.append(
                {
                    "n": n,
                    "a": a,
                    "labels": size,
                    "fwht_ms": round(fwht_ms, 3),
                    "all_pointwise_ms": round(all_pointwise_ms, 3),
                    "fwht_faster": fwht_ms < all_pointwise_ms,
                }
            )
    return records


def run_welch_row(n, a, *, direct_max_n=31, n_fresh=5, n_samples=21, seed_base=503068):
    max_fresh = (1 << n) - 2
    if not (1 <= n_fresh <= max_fresh):
        raise ValueError(f"n_fresh must satisfy 1 <= n_fresh <= {max_fresh} for n={n}, got {n_fresh}")
    if n_samples < 1:
        raise ValueError(f"n_samples must be >= 1, got {n_samples}")
    mod = irreducible_modulus(n)
    d = (1 << ((n - 1) // 2)) + 3
    genus = (d - 1) // 2
    ab_mag = 1 << ((n + 1) // 2)
    y_target = 5

    # 1. Single uniform protocol: cold signed setup + first uncached signed query at y = 5
    # measured end-to-end on one fresh object.
    t_cold_start = time.perf_counter()
    model = fc.FoldedPower(mod, a, "Welch", welch_mod4=True)
    t_setup_done = time.perf_counter()
    w_target = model.walsh(y_target)
    t_cold_end = time.perf_counter()

    setup_ms = (t_setup_done - t_cold_start) * 1e3
    first_query_ms = (t_cold_end - t_setup_done) * 1e3
    cold_total_ms = (t_cold_end - t_cold_start) * 1e3
    assert w_target in (0, ab_mag, -ab_mag), f"Welch n={n} value outside AB spectrum: {w_target}"

    # 2. Fresh post-setup signed queries across n_fresh distinct uncached physical words
    rng_lbl = random.Random(seed_base + 17 * n + a)
    fresh_labels = []
    seen = {0, y_target}
    while len(fresh_labels) < n_fresh:
        cand = rng_lbl.getrandbits(n)
        if cand not in seen:
            seen.add(cand)
            fresh_labels.append(cand)

    fresh_times = []
    fresh_vals = []
    for y in fresh_labels:
        t0 = time.perf_counter()
        wy = model.walsh(y)
        fresh_times.append((time.perf_counter() - t0) * 1e3)
        assert wy in (0, ab_mag, -ab_mag)
        fresh_vals.append(wy)

    # 3. Incremental zero-slack (J = h + 1, 1-bit support) graph setup on the prepared model
    t0 = time.perf_counter()
    sup_eng = model.support_engine()
    sup_setup_ms = (time.perf_counter() - t0) * 1e3

    # Verify support consistency on y_target, all fresh labels, and y = 0
    t0 = time.perf_counter()
    nz_target = model.support_nonzero(y_target)
    sup_query_ms = (time.perf_counter() - t0) * 1e3
    assert nz_target == (w_target != 0)
    for y, wy in zip(fresh_labels, fresh_vals):
        assert model.support_nonzero(y) == (wy != 0)
    assert model.walsh(0) == 0
    assert not model.support_nonzero(0)

    # 4. Exact Born samples (n_samples seeded draws) using zero-slack 1-bit J = h + 1 sampler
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
    assert abs(model.walsh(sampled_words[0])) == ab_mag

    # 5. Independent verification:
    # - For n <= direct_max_n: exact streaming C++17 -O3 direct oracle match on y_target
    # - For n > direct_max_n: exact multiplicative covariance W(a c^d, c beta) = W(a, beta)
    direct_ms = None
    verification_mode = None
    if n <= direct_max_n:
        t0 = time.perf_counter()
        w_dir = fc.direct_power_walsh(model.field, a, d, y_target)
        direct_ms = (time.perf_counter() - t0) * 1e3
        assert w_dir == w_target, f"Direct mismatch at n={n} a={a}: dp={w_target} vs dir={w_dir}"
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
        sep = {
            k: (str(v) if isinstance(v, Fraction) else v)
            for k, v in sep.items()
        }

    return {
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
        "first_query_ms": round(first_query_ms, 3),
        "cold_total_ms": round(cold_total_ms, 3),
        "fresh_query_p50_ms": round(median(fresh_times), 3),
        "fresh_query_p90_ms": round(p90(fresh_times), 3),
        "support_setup_ms": round(sup_setup_ms, 3),
        "support_query_ms": round(sup_query_ms, 3),
        "sample_p50_ms": round(median(sample_times), 3),
        "sample_p90_ms": round(p90(sample_times), 3),
        "n_fresh_labels": n_fresh,
        "n_samples": n_samples,
        "mean_proposals": round(sum(proposals_list) / len(proposals_list), 2),
        "direct_cpp_ms": round(direct_ms, 3) if direct_ms is not None else None,
        "walsh_y5": w_target,
        "verification": verification_mode,
        "separation": sep,
    }


def main():
    parser = argparse.ArgumentParser(description="Run uniform uncached Welch polynomial-regime benchmark.")
    parser.add_argument("--max-n", type=int, default=61, help="Maximum odd degree n (default: 61).")
    parser.add_argument("--direct-max-n", type=int, default=31, help="Max n for direct C++ oracle (default: 31).")
    parser.add_argument("--n-fresh", type=int, default=5, help="Distinct uncached post-setup labels per row.")
    parser.add_argument("--n-samples", type=int, default=21, help="Seeded exact Born draws per row.")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "welch_scaling.json")
    args = parser.parse_args()

    degrees = list(range(5, args.max_n + 1, 2))
    rows = []
    print(
        f"{'n':>3} {'a':>2} {'d':>10} {'genus':>9} {'edges':>6} "
        f"{'setup':>8} {'cold':>8} {'fresh50':>8} {'samp50':>8} {'samp90':>8} {'dir C++':>9} {'verify'}"
    )
    for n in degrees:
        for a in (1, 3):
            row = run_welch_row(
                n,
                a,
                direct_max_n=args.direct_max_n,
                n_fresh=args.n_fresh,
                n_samples=args.n_samples,
            )
            rows.append(row)
            d_str = f"{row['direct_cpp_ms']:.2f}" if row["direct_cpp_ms"] is not None else "—"
            print(
                f"{n:>3} {a:>2} {row['d']:>10} {row['genus']:>9} {row['live_edges']:>6} "
                f"{row['setup_ms']:>8.2f} {row['cold_total_ms']:>8.2f} "
                f"{row['fresh_query_p50_ms']:>8.2f} {row['sample_p50_ms']:>8.2f} "
                f"{row['sample_p90_ms']:>8.2f} {d_str:>9} {row['verification']}",
                flush=True,
            )

    fwht_small_n = run_fwht_small_n()
    payload = {
        "protocol": {
            "description": (
                "Uniform uncached protocol across all widths: single cold setup + first uncached "
                "query at y=5 measured end-to-end on a fresh model; median/p90 fresh post-setup "
                "query across n_fresh distinct uncached labels; median/p90 exact Born sampling "
                "across n_samples seeded draws after incremental support setup."
            ),
            "n_fresh_labels": args.n_fresh,
            "n_samples": args.n_samples,
            "direct_max_n": args.direct_max_n,
        },
        "host": {
            "platform": platform.platform(),
            "python": platform.python_version(),
            "processor": platform.processor(),
            "native_kernel": fc.native_library() is not None,
        },
        "degrees": degrees,
        "direct_max_n": args.direct_max_n,
        "fwht_small_n": fwht_small_n,
        "rows": rows,
    }
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {len(rows)} benchmark rows + {len(fwht_small_n)} FWHT records to {args.out}")


if __name__ == "__main__":
    main()
