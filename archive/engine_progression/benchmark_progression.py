#!/usr/bin/env python3
"""Benchmark archived Welch engines one Linux process per generation, width and thread count."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys
from time import perf_counter


BUNDLE = Path(__file__).resolve().parent
ENGINES = {
    "gen0": ("gen0_v10_baseline", 61),
    "gen1": ("gen1_constant_slack_wide_n3", 251),
    "gen2": ("gen2_valuation_norm_1t_n2", 2001),
    "gen3": ("gen3_streaming_16t_n2", 2001),
}
SEED = 503068
COEFFICIENT = 3


def timed(fn, *args, **kwargs):
    start = perf_counter()
    result = fn(*args, **kwargs)
    return result, perf_counter() - start


def peak_rss_kib():
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith("VmHWM:"):
            _, amount, unit = line.split()
            if unit != "kB":
                raise RuntimeError(f"Unrecognized VmHWM unit {unit!r}")
            return int(amount)
    raise RuntimeError("Linux /proc/self/status is missing VmHWM")


def fresh_labels(n):
    rng = random.Random(SEED + 17 * n + COEFFICIENT)
    labels = [5]
    while len(labels) < 3:
        word = rng.getrandbits(n)
        if word and word not in labels:
            labels.append(word)
    return labels


def run_worker(generation, n, threads):
    # The launcher supplies exactly one generation directory in PYTHONPATH.
    import folded_carries as fc

    kernel_dir = BUNDLE / ENGINES[generation][0] / "folded_carries"
    if Path(fc.__file__).resolve().parent != kernel_dir:
        raise RuntimeError(f"Imported unexpected engine at {fc.__file__}")
    library_file = kernel_dir / "_carry_kernel.so"
    if not library_file.exists():
        raise RuntimeError(f"Run {kernel_dir.parent / 'build.sh'} first")
    library = fc.native_library()
    if library is None or Path(library._name).resolve() != library_file:
        raise RuntimeError(f"Could not load {library_file}")

    # Include canonical field selection and the signed graph in cold model setup.
    start = perf_counter()
    modulus = fc.irreducible_modulus(n)
    model = fc.FoldedPower(modulus, COEFFICIENT, "Welch", native=True, welch_mod4=True)
    setup_s = perf_counter() - start
    if generation == "gen3" and model.threads != threads:
        raise RuntimeError(f"Requested {threads} threads, model configured {model.threads}")

    labels = fresh_labels(n)
    magnitude = 1 << ((n + 1) // 2)
    signs, durations = [], []
    for y in labels:
        walsh, elapsed = timed(model.walsh, y)
        if walsh not in (-magnitude, 0, magnitude):
            raise ArithmeticError(f"Invalid Welch amplitude at y={y:#x}")
        signs.append(walsh // magnitude)
        durations.append(elapsed)

    _, support_setup_s = timed(model.support_engine)
    support, support_s = timed(model.support_nonzero, labels[0])
    if support != bool(signs[0]):
        raise ArithmeticError("Signed and support engines disagree at y=5")

    born_rng = random.Random(SEED + 1009 * n + COEFFICIENT)
    proposals = 0

    def draw(width):
        nonlocal proposals
        if width != n:
            raise RuntimeError(f"Welch sampler requested {width} bits for n={n}")
        proposals += 1
        return born_rng.getrandbits(width)

    born, born_s = timed(model.sample, draw, zero_slack=True)
    if proposals < 1 or not model.support_nonzero(born):
        raise ArithmeticError("Born sample failed its support check")
    digest = hashlib.sha256(born.to_bytes((n + 7) // 8, "little")).hexdigest()
    rss_kib = peak_rss_kib()
    return {
        "generation": generation, "n": n, "threads": threads,
        "setup_s": setup_s, "signed_s": median(durations),
        "support_setup_s": support_setup_s, "support_s": support_s,
        "born_s": born_s, "born_proposals": proposals,
        "vmhwm_kib": rss_kib, "peak_rss_mb": rss_kib * 1024 / 1_000_000,
        "walsh_sign": signs[0], "born_sha256": digest,
        "modulus_hex": hex(modulus), "signed_labels_hex": [hex(y) for y in labels],
        "signed_signs": signs, "signed_query_s": durations,
        "support_nonzero": support, "born_word_hex": hex(born),
    }


def launch(generation, n, threads):
    directory = BUNDLE / ENGINES[generation][0]
    env = dict(os.environ, PYTHONPATH=str(directory), FOLDED_CARRIES_THREADS=str(threads),
               FOLDED_CARRIES_DISABLE_NATIVE="0")
    cmd = [sys.executable, "-B", "-S", str(Path(__file__).resolve()), "--worker",
           generation, str(n), str(threads)]
    result = subprocess.run(cmd, cwd=directory, env=env, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(f"{generation} at n={n}, {threads}T failed (exit {result.returncode})")
    return json.loads(result.stdout)


def check_equivalence(reference, row):
    for key in ("modulus_hex", "signed_labels_hex", "signed_signs", "support_nonzero",
                "walsh_sign", "born_proposals", "born_word_hex", "born_sha256"):
        if row[key] != reference[key]:
            raise ArithmeticError(
                f"n={row['n']}, {row['generation']} {row['threads']}T disagrees with "
                f"{reference['generation']} {reference['threads']}T on {key}: "
                f"{row[key]!r} vs {reference[key]!r}"
            )


def markdown(rows):
    lines = [
        "| Gen | n | Threads | Setup (s) | Signed median (s) | Support setup (s) | "
        "Support (s) | Born (s) | Proposals | Peak RSS (MB) | Sign at y=5 | Born SHA-256 (prefix) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in rows:
        lines.append(
            "| {generation} | {n} | {threads} | {setup_s:.5f} | {signed_s:.5f} | "
            "{support_setup_s:.5f} | {support_s:.5f} | {born_s:.5f} | {born_proposals} | "
            "{peak_rss_mb:.2f} | {walsh_sign} | `{born_sha256:.12}` |".format(**r)
        )
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--smoke", action="store_true", help="n=31,61, one thread in all engines")
    mode.add_argument("--full", action="store_true", help="run all capped widths through n=2001")
    mode.add_argument("--worker", nargs=3, help=argparse.SUPPRESS)
    parser.add_argument("--out", type=Path, help="JSON destination (default: progression_MODE.json in bundle)")
    args = parser.parse_args()
    if args.worker:
        generation, n, threads = args.worker
        print(json.dumps(run_worker(generation, int(n), int(threads))))
        return
    if not Path("/proc/self/status").is_file():
        parser.error("Linux procfs is required to measure process-local VmHWM")
    mode_name = "smoke" if args.smoke else "full"
    out = args.out or BUNDLE / f"progression_{mode_name}.json"
    if out.suffix.lower() != ".json":
        parser.error("--out must name a .json file")
    widths = [31, 61] if args.smoke else [31, 61, 123, 251, 501, 1001, 2001]
    rows = []
    for n in widths:
        reference = None
        for generation, (_, cap) in ENGINES.items():
            if n > cap:
                continue
            for threads in ((1, 16) if generation == "gen3" and args.full else (1,)):
                print(f"Running {generation} at n={n}, {threads}T", file=sys.stderr, flush=True)
                row = launch(generation, n, threads)
                if reference is None:
                    reference = row
                else:
                    check_equivalence(reference, row)
                rows.append(row)

    report = {
        "mode": mode_name, "degrees": widths, "coefficient": COEFFICIENT, "seed_base": SEED,
        "host": {"platform": platform.platform(), "python": platform.python_version(),
                 "machine": platform.machine()},
        "protocol": {
            "setup": "Prebuilt native library loaded, then time canonical modulus selection and FoldedPower.",
            "signed": "Median of three distinct fresh labels, starting with y=5. Exact signs are W / 2^((n+1)/2).",
            "support": "Incremental zero-slack graph setup followed by one support query at y=5.",
            "born": "One zero-slack sample with Random(seed_base + 1009*n + coefficient). "
                    "SHA-256 covers the accepted word in ceil(n/8) little-endian bytes.",
            "memory": "Each cell reads its own Linux VmHWM in KiB after checking the draw. MB is decimal.",
        },
        "equivalence": "All rows at each width agreed on the field, labels, signs, support, "
                       "accepted word, SHA-256, and proposal count.",
        "rows": rows,
    }
    table = markdown(rows) + "\n"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    out.with_suffix(".md").write_text(table, encoding="utf-8")
    print(table, end="")
    print(f"Wrote {out} and {out.with_suffix('.md')}", file=sys.stderr)


if __name__ == "__main__":
    main()
