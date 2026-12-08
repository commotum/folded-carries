"""Live scale checks. Each JSON line records a completed operation on real inputs."""
import hashlib
import json
import random
import time

from .welch_doubling import WelchDoublingEngine


def _check(ok, message):
    if not ok:
        raise AssertionError(message)


def _full_degree(bits, period):
    n = period.n
    mask = (1 << n) - 1
    return all((((bits << (n//f)) & mask) | (bits >> (n-n//f))) != bits
               for f in period.prime_divisors)


def _event(engine, name, start, **extra):
    elapsed = time.perf_counter()-start
    stats = engine.stats()
    row = {key: stats[key] for key in ("n", "threads", "peak_rss_kib")}
    if name not in ("covariance transform", "setup"):
        if name == "Born":
            row["sample_totals"] = stats["last_sample"]
        for key in ("backend", "complete", "bulk_scheduled", "bulk_products",
                    "forward_ntts", "inverse_ntts", "lifetime_forward_ntts",
                    "lifetime_inverse_ntts", "peak_live", "levels"):
            row[key] = stats[key]
    row.update(operation=name, seconds=elapsed, **extra)
    print(json.dumps(row, separators=(",", ":")), flush=True)


def run_scale(n, million_levels=6, million_full_signed=False):
    """Check deterministic samples, residues, and an independent covariance evaluation.

    Start each width in a fresh process for width-specific Linux VmHWM.
    The default million-degree signed profile ends after the first mature
    doubling. Pass million_full_signed=True to evaluate both complete signs.
    """
    if n not in (9995, 100001, 1000001):
        raise ValueError("scale widths are 9995, 100001, 1000001")
    seed = 4 if n == 1000001 else 401
    start = time.perf_counter()
    with WelchDoublingEngine(n, threads=16) as engine:
        _event(engine, "setup", start)
        start = time.perf_counter()
        label, proposals = engine.sample_born(random.Random(seed))
        digest = hashlib.sha256(label.to_bytes((n+7)//8, "little")).hexdigest()
        _event(engine, "Born", start, seed=seed, proposals=proposals, label_sha256=digest)
        # A new independent engine evaluates the transformed field inputs.
        c = random.Random(4001).getrandbits(n)
        _check(all(_full_degree(x, engine.period) for x in (c, label)), "input lies in a proper subfield")
        start = time.perf_counter()
        ap, yp = engine.covariance_transform(engine.a_bits, label, c)
        _check(ap != engine.a_bits and yp != label, "unchanged covariance inputs")
        _check(all(_full_degree(x, engine.period) for x in (ap, yp)), "transformed input lies in a proper subfield")
        _event(engine, "covariance transform", start)
        if n == 1000001:
            with WelchDoublingEngine(n, a_bits=ap, threads=16) as other:
                start = time.perf_counter()
                _check(other.support(yp), "million-degree support covariance failed")
                _event(other, "support covariance", start, support=True)
            start = time.perf_counter()
            if not million_full_signed:
                engine.profile_levels(label, million_levels)
                _event(engine, "signed profile", start)
                return
        start = time.perf_counter()
        result = engine.residues(label)
        _check(abs(result[0]) == 1, "Born draw has zero signed coefficient")
        _event(engine, "signed", start, residues=result)
        with WelchDoublingEngine(n, a_bits=ap, threads=16) as other:
            start = time.perf_counter()
            transformed = other.residues(yp)
            _check(transformed == result, (result, transformed))
            _event(other, "signed covariance", start, residues=transformed)
    if n != 1000001:
        with WelchDoublingEngine(n, threads=1) as serial:
            start = time.perf_counter()
            if n == 9995:
                _check(serial.sample_born(random.Random(seed)) == (label, proposals), "1T/16T Born mismatch")
                _event(serial, "Born", start, seed=seed, proposals=proposals, label_sha256=digest)
                start = time.perf_counter()
                _check(serial.residues(label) == result, "1T/16T signed mismatch")
                _event(serial, "signed", start, residues=result)
                start = time.perf_counter()
                serial_pair = serial.covariance_transform(serial.a_bits, label, c)
                _check(serial_pair == (ap, yp), "1T/16T covariance-transform mismatch")
                _event(serial, "covariance transform", start)
                with WelchDoublingEngine(n, a_bits=ap) as changed:
                    start = time.perf_counter()
                    serial_changed = changed.residues(yp)
                    _check(serial_changed == result, "single-thread covariance mismatch")
                    _event(changed, "signed covariance", start, residues=serial_changed)
            else:
                _check(serial.support(label), "1T/16T support mismatch")
                _event(serial, "support", start, support=True)
