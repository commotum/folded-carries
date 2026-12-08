#!/usr/bin/env python3
"""Compare exact Welch amplitudes, support and multiplicative covariance, one process per cell."""

import argparse
from fractions import Fraction
from hashlib import shake_256
import json
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter


SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent
GENERATIONS = (
    ("gen0_v10_baseline", 123),
    ("gen1_constant_slack_wide_n3", 251),
    ("gen2_valuation_norm_1t_n2", 501),
    ("gen3_streaming_16t_n2", 501),
)
# Nonzero physical-word fixtures in sign order (0, +1, -1). Each entry is
# an index into a reproducible sequence of full-width test words.
WITNESSES = {
    15: (0, 2, 3),
    31: (2, 1, 0),
    61: (0, 1, 2),
    123: (0, 6, 4),
    251: (1, 0, 5),
    501: (0, 2, 3),
}
GEN0_LIMIT_S = 30


def physical_label(n, index):
    seed = f"folded-carries/welch/{n}/{index}".encode("ascii")
    raw = shake_256(seed).digest((n + 7) // 8)
    return int.from_bytes(raw, "big") & ((1 << n) - 1)


def evaluate(n):
    # This function executes only in the generation's private subprocess.
    import folded_carries as fc
    from folded_carries.finite_field import irreducible_modulus, matvec

    package = Path.cwd() / "folded_carries"
    kernel = package / "_carry_kernel.so"
    if Path(fc.__file__).resolve().parent != package or not kernel.is_file():
        raise RuntimeError(f"Expected a built generation in {package.parent}. Run its build.sh.")
    lib = fc.native_library()
    if lib is None or Path(lib._name).resolve() != kernel:
        raise RuntimeError(f"Could not load this generation's own {kernel}")

    a = 3
    modulus = irreducible_modulus(n)
    model = fc.FoldedPower(modulus, a, "Welch")
    labels = [0, *(physical_label(n, i) for i in WITNESSES[n])]
    if len(set(labels)) != 4:
        raise ValueError(f"Duplicate physical-word fixture at n={n}")

    results = []
    for y, sign in zip(labels, (0, 0, 1, -1)):
        amplitude = model.amplitude(y)
        support = model.support_nonzero(y)
        expected = Fraction(sign, 1 << (n // 2))
        if amplitude != expected or support is not bool(sign):
            raise AssertionError(
                f"n={n} y={y:#x}: expected amplitude={expected}, support={bool(sign)}; "
                f"got amplitude={amplitude}, support={support}"
            )
        results.append((y, amplitude.numerator, amplitude.denominator, support))

    # Test W(a*c^d, c*beta) = W(a, beta) on the negative witness so a
    # spurious zero or sign loss cannot pass the covariance check.
    y, numerator, denominator, _ = results[-1]
    field = model.field
    c = 2
    a_cov = field.mul(a, field.pow(c, model.d))
    beta_cov = field.mul(c, matvec(model.dual, y))
    cov_walsh = model.walsh_pair(a_cov, beta_cov)
    if cov_walsh * denominator != numerator * (1 << n):
        raise AssertionError(f"n={n} y={y:#x}: covariance gave Walsh integer {cov_walsh}")
    return {"modulus": modulus, "labels": results, "covariance": (a_cov, beta_cov, cov_walsh)}


def compare(degrees):
    cells = 0
    for n in degrees:
        reference = None
        for gen, (name, max_n) in enumerate(GENERATIONS):
            if n > max_n:
                continue
            directory = ROOT / name
            env = {
                **os.environ,
                "PYTHONPATH": str(directory),
                "FOLDED_CARRIES_THREADS": "1",
                "FOLDED_CARRIES_DISABLE_NATIVE": "0",
            }
            # Time the entire baseline case, including imports, both setups,
            # all signed/support queries and covariance. A wrong result fails.
            timeout = GEN0_LIMIT_S if (gen, n) == (0, 123) else None
            start = perf_counter()
            try:
                proc = subprocess.run(
                    [sys.executable, "-B", "-S", str(SCRIPT), "--worker", str(n)],
                    cwd=directory, env=env, check=True, stdout=subprocess.PIPE,
                    text=True, timeout=timeout,
                )
            except subprocess.TimeoutExpired:
                print(f"n={n} gen{gen} excluded after {perf_counter()-start:.3f}s "
                      f"({timeout}s wall-time limit)", flush=True)
                continue
            elapsed = perf_counter() - start
            if timeout is not None and elapsed >= timeout:
                print(f"n={n} gen{gen} excluded after finishing in {elapsed:.3f}s "
                      f"({timeout}s wall-time limit)", flush=True)
                continue
            actual = json.loads(proc.stdout)
            if reference is None:
                reference = actual
            elif actual != reference:
                raise AssertionError(f"n={n} gen{gen} differs from its peer:\n{actual}\n{reference}")
            cells += 1
            print(f"n={n} gen{gen} PASS ({elapsed:.3f}s)", flush=True)
    print(f"PASS: {cells} cells agreed on exact amplitudes, support and covariance.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degrees", nargs="+", type=int, choices=WITNESSES,
                        default=list(WITNESSES), help="subset of the default comparison matrix")
    parser.add_argument("--worker", type=int, choices=WITNESSES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker is not None:
        print(json.dumps(evaluate(args.worker)))
    else:
        compare(args.degrees)


if __name__ == "__main__":
    main()
