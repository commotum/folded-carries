#!/usr/bin/env python3
"""Verify the native Welch evaluator and run the separate scale benchmarks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import perf_counter
from unittest.mock import patch

from doubling_engine import WelchDoublingEngine, find_gaussian_period
from doubling_engine._schedule import compile_plan
import verify_subquadratic_doubling as ref


def check_equal(actual, expected, context):
    if actual != expected:
        raise AssertionError(f"{context}: expected {expected!r}, got {actual!r}")


def parallel_fixture():
    rng = Random(3028)
    a = rng.getrandbits(251)
    for _ in range(3):
        y = rng.getrandbits(251)
    return a, y


def check_worker_counts():
    a, y = parallel_fixture()
    # The pre-upgrade binary gave (1,7,0). Check against the independent
    # Python carry evaluator too, so a shared regression cannot pass here.
    oracle = ReferencePeriod(find_gaussian_period(251))
    ring = oracle.mod8
    expected = ref.Plan(251, True).evaluate(
        ring, ring.lift(oracle.embed(ring, a)), ring.lift(oracle.embed(ring, y)), residues=True)
    check_equal(expected, (1, 7, 0), "signed reference")
    for workers in (1, 4, 16, 32, 64):
        start = perf_counter()
        with WelchDoublingEngine(251, a, threads=workers, support_backend="ntt") as engine:
            check_equal(engine.residues(y), expected, ("signed", workers))
            check_equal(engine.support(y), True, ("support NTT", workers))
        with WelchDoublingEngine(251, a, threads=workers, support_backend="packed") as engine:
            check_equal(engine.support(y), True, ("packed support", workers))
        print(f"n=251, {workers} workers passed ({perf_counter()-start:.3f} s).", flush=True)
    for workers in (0, 129):
        try:
            WelchDoublingEngine(5, threads=workers)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid thread count {workers}")
    with WelchDoublingEngine(5, threads=128) as engine:
        check_equal(engine.threads, 128, "worker ceiling")


def check_checkpoint(n, *, dense=False):
    if n == 251:
        a, y = parallel_fixture()
    elif dense:
        rng = Random(9995)
        a, y = rng.getrandbits(n), rng.getrandbits(n)
    else:
        # Use the scalar subfield at the larger width for the workstation's
        # five-second budget. n=251 exercises full nonconstant payloads.
        a = y = (1 << n)-1
    with TemporaryDirectory(prefix="welch-level-") as directory:
        plan = compile_plan(n, True)
        k = len(plan.levels)//2
        path = Path(directory, "welch-level.chk")
        with WelchDoublingEngine(n, a, threads=1) as engine:
            with patch.dict(os.environ, WD_CHECKPOINT_DIR=""):
                expected = engine.residues(y)
            engine.profile_levels(y, k, signed=True, checkpoint_dir=directory)
        with path.open("rb") as f:
            header = json.loads(f.readline(4096))
        for key, value in (("n", n), ("p", find_gaussian_period(n).p), ("t", 2),
                           ("level_idx", k-1), ("chain_len", len(plan.levels))):
            check_equal(header[key], value, ("checkpoint", key))
        for key, bits in (("a_sha256", a), ("y_sha256", y)):
            digest = hashlib.sha256(bits.to_bytes((n+7)//8, "little")).hexdigest()
            check_equal(header[key], digest, ("checkpoint", key))
        if n == 251:
            # Force failure while publishing a replacement. A fresh engine
            # must still open and resume the previously committed generation.
            before = path.read_bytes()
            try:
                with WelchDoublingEngine(n,a) as engine, patch(
                        "os.replace", side_effect=OSError("simulated preemption before rename")):
                    engine.residues(y, checkpoint_dir=directory)
            except (OSError, RuntimeError) as exc:
                if "preemption" not in str(exc):
                    raise
            else:
                raise AssertionError("publication fault failed to interrupt evaluation")
            check_equal(path.read_bytes(), before, "committed checkpoint after failed publish")
        with WelchDoublingEngine(n, a, threads=1) as restored:
            with patch.dict(os.environ, WD_CHECKPOINT_DIR=directory):
                check_equal(restored.residues(y), expected, ("resumed residues", n))
            stats = restored.stats()
            check_equal(stats["resumed_level_idx"], k-1, "resume index")
            computed = [rec["length"] for rec in stats["levels"]]
            if computed[:1] == [1]:  # The seed is the only permitted recomputation.
                computed.pop(0)
            check_equal(computed, [row[0] for row in plan.levels[k:]], "resumed suffix")
        if n == 251:
            with WelchDoublingEngine(n, a) as engine:
                try:
                    engine.residues(y^1, checkpoint_dir=directory)
                except ValueError:
                    pass
                else:
                    raise AssertionError("accepted checkpoint for another label")
                with path.open("r+b") as file:
                    file.seek(-1, os.SEEK_END)
                    digest_byte = file.read(1)[0]
                    file.seek(-1, os.SEEK_END)
                    file.write(bytes([digest_byte^1]))
                try:
                    engine.residues(y, checkpoint_dir=directory)
                except (ValueError, RuntimeError):
                    pass
                else:
                    raise AssertionError("accepted damaged checkpoint")
    print(f"n={n} resumed at level {k}, residues {expected}.", flush=True)


class ReferencePeriod:
    """Python reference cyclic ring with explicit coset masks for bit labels."""
    def __init__(self, certificate):
        self.n, self.p = certificate.n, certificate.p
        subgroup = [pow(certificate.subgroup_generator, i, self.p)
                    for i in range(certificate.t)]
        self.reps = [pow(2, j, self.p) for j in range(self.n)]
        self.masks = [sum(1 << (k*u % self.p) for u in subgroup) for k in self.reps]
        self.binary = ref.Ring(self.n, 1, prime=self.p)
        self.mod8 = ref.Ring(self.n, 3, prime=self.p)

    def embed(self, ring, word):
        value = 0
        while word:
            low = word & -word
            value |= self.masks[low.bit_length()-1]
            word ^= low
        return ring.pack(value)

    def compact(self, ring, word):
        c0 = word & 1
        return sum((c0 ^ ((word >> (ring.w*k)) & 1)) << j
                   for j, k in enumerate(self.reps))

    def covariance(self, a, b, c):
        ring = self.binary
        z = self.embed(ring, c)
        # Exponentiate directly to exercise an independent arithmetic path.
        power = ring.power(z, (1 << ((self.n-1)//2))+3)
        return tuple(self.compact(ring, ring.mul(self.embed(ring, x), y))
                     for x, y in ((a, power), (b, z)))

    def direct_spectrum(self, a):
        """Evaluate the Boolean phase at every x, then sum its Walsh spectrum."""
        n = self.n
        f = ref.period_modulus(n, self.p, self.masks[0])
        conj = [ref.gf_pow(2, 1 << j, f) for j in range(n)]
        field = [0] * (1 << n)
        for x in range(1, len(field)):
            low = x & -x
            field[x] = field[x ^ low] ^ conj[low.bit_length()-1]
        if len(set(field)) != 1 << n:
            raise AssertionError("normal coordinates do not span the polynomial field")
        trace = ref.trace_mask(f)
        for i in range(n):
            for j in range(n):
                trace_pair = (ref.gf_mul(conj[i], conj[j], f) & trace).bit_count() & 1
                check_equal(trace_pair, int(i == j), ("trace dual", n, i, j))
        d = (1 << ((n-1)//2))+3
        phase = []
        for x in field:
            nonlinear = ref.gf_mul(field[a], ref.gf_pow(x, d, f), f)
            phase.append(1 - 2*((nonlinear & trace).bit_count() & 1))
        # The character (-1)**(x dot y) uses the physical normal coordinates.
        step = 1
        while step < len(phase):
            for start in range(0, len(phase), 2*step):
                for j in range(start, start+step):
                    left, right = phase[j], phase[j+step]
                    phase[j], phase[j+step] = left+right, left-right
            step *= 2
        return phase


def byte_tables(columns):
    """Tabulate an F2-linear map on each byte of its input."""
    tables = []
    for start in range(0, len(columns), 8):
        block = [0]
        for column in columns[start:start+8]:
            block += [value ^ column for value in block]
        tables.append(block)
    return tables


class DirectTraceBlocks:
    """Direct integer sum over all x=g**j, with bounded-size trace blocks.

    For multiplier m and field input v the binary trace sequence
    Tr(v), Tr(vm), ..., Tr(vm**(B-1)) and the next state v*m**B are
    F2-linear in v. Tabulate both together for each input byte. XORing the
    two sequences for multipliers g and g**d gives B exact phase bits.
    """
    def __init__(self, oracle):
        n = self.n = oracle.n
        self.block = min(8192, 1 << n)
        f = ref.period_modulus(n, oracle.p, oracle.masks[0])
        self.trace = ref.trace_mask(f)
        self.coordinates = [ref.gf_pow(2, 1 << j, f) for j in range(n)]
        g = ref.primitive(f)
        d = (1 << ((n-1)//2)) + 3
        self.y_offset = ((n+7)//8)*8
        self.tables = []
        for m, offset in ((ref.gf_pow(g, d, f), 0), (g, self.y_offset)):
            step = byte_tables([ref.gf_mul(m, 1 << j, f) for j in range(n)])
            columns = []
            for j in range(n):
                state = 1 << j
                trace_bytes = bytearray(self.block//8)
                for i in range(self.block):
                    trace_bytes[i//8] |= ((state & self.trace).bit_count() & 1) << (i % 8)
                    moved = 0
                    for table in step:
                        moved ^= table[state & 255]
                        state >>= 8
                    state = moved
                columns.append(int.from_bytes(trace_bytes, "little") |
                               (state << (self.block+offset)))
            self.tables.extend(byte_tables(columns))

    def poly_word(self, bits):
        word = 0
        for i, coord in enumerate(self.coordinates):
            if (bits >> i) & 1:
                word ^= coord
        return word

    def walsh(self, a_bits, y_bits):
        a, y = self.poly_word(a_bits), self.poly_word(y_bits)
        state = a | (y << self.y_offset)
        ones = 0
        # Exactly 2**n steps cover g**0 through g**(2**n-1), including
        # x=1 twice. Replace its duplicate by the zero phase at x=0.
        for _ in range((1 << self.n)//self.block):
            payload = 0
            for table in self.tables:
                payload ^= table[state & 255]
                state >>= 8
            state = payload >> self.block
            ones += payload.bit_count() - state.bit_count()
        ones -= ((a ^ y) & self.trace).bit_count() & 1
        return (1 << self.n) - 2*ones


def check_schedule():
    certificates = {
        9995: (19991, 9995, (18662, 1024)),
        100001: (200003, 200002, (127550, 194244)),
        1000001: (2000003, 2000002, (1537659, 184111)),
    }
    for n, expected in certificates.items():
        cert = find_gaussian_period(n, 2)
        check_equal((cert.p, cert.order, cert.residues), expected, ("type-2 certificate", n))
        check_equal(pow(2, cert.order, cert.p), 1, ("order witness", n))
        for q in ref.factors(cert.order):
            if pow(2, cert.order//q, cert.p) == 1:
                raise AssertionError(f"ord_p(2) is not minimal for n={n}")
    counts = {
        9995: (10104, 120513), 10001: (10604, 125098),
        100001: (14491, 172818), 1000001: (18166, 216989),
    }
    for n, expected in counts.items():
        for signed in (False, True):
            plan = compile_plan(n, signed)
            check_equal(plan.scheduled_products, expected[int(signed)], ("plan count", n, signed))
            check_equal(max(slots for _, slots, _ in plan.levels), 1044 if signed else 164,
                        ("peak scalar registers", n, signed))
    check_equal(find_gaussian_period(10001).t, 36, "general-type search")
    print("Exact schedule counts and live-register bounds passed.", flush=True)


def check_width(n, period_type=None):
    rng = Random(2123672*n + (period_type or 0))
    a = rng.randrange(1, 1 << n)
    unit = (1 << n)-1
    scale = 1 << ((n+1)//2)
    start = perf_counter()
    with WelchDoublingEngine(n, a_bits=a, period_type=period_type) as engine:
        oracle = ReferencePeriod(engine.period)
        signs = {}
        if n <= 11:
            # Exhaust every physical label for this nonlinear coefficient.
            direct = oracle.direct_spectrum(a)
            for y, expected in enumerate(direct):
                check_equal(engine.support(y), expected != 0, ("support", n, y))
                check_equal(engine.walsh(y), expected, ("Walsh", n, y))
                signs.setdefault(expected//scale, y)
            check_equal(sum(w != 0 for w in direct), 1 << (n-1), ("support size", n))
        else:
            for y in [rng.getrandbits(n) for _ in range(64)]:
                s = engine.signed(y)
                check_equal(engine.support(y), bool(s), ("support/sign", n, y))
                signs.setdefault(s, y)
                if len(signs) == 3:
                    break
        check_equal(set(signs), {-1, 0, 1}, ("observed signs", n))
        if n == 5:
            class TwoProposals:
                def __init__(self):
                    self.draws = iter((signs[0], signs[1]))

                def getrandbits(self, width):
                    check_equal(width, n, "proposal width")
                    return next(self.draws)

            check_equal(engine.sample_born(TwoProposals()), (signs[1], 2), "rejection count")
        if n in (5, 9, 11, 23, 29, 35):
            blocked = DirectTraceBlocks(oracle)
            selected = [(-1, signs[-1])] if n == 35 else signs.items()
            for sign, y in selected:
                expected = direct[y] if n <= 11 else sign*scale
                check_equal(blocked.walsh(a, y), expected, ("direct character sum", n, y))

        # Compare genuine degree-n coordinate inputs and their signed moments
        # with the original Kronecker-packed reference. Each mode follows its
        # own reference Plan, including support's independent register mask.
        labels = list(dict.fromkeys([signs[-1], signs[1], signs[0], 0]))
        qplan, binary = ref.Plan(n, False), oracle.binary
        splan, ring = ref.Plan(n, True), oracle.mod8
        aq = oracle.embed(binary, a)
        lift_a = ring.lift(oracle.embed(ring, a))
        for y in labels:
            lift_y = ring.lift(oracle.embed(ring, y))
            expected = splan.evaluate(ring, lift_a, lift_y, residues=True)
            check_equal(engine.residues(y), expected, ("prototype Q,T", n, y))
            bits = qplan.evaluate(binary, aq, oracle.embed(binary, y))
            check_equal(engine.support(y), bool(bits), ("prototype support", n, y))
            if n == 5:
                check_equal(expected[1:], ref.raw_divided(ring, lift_a, lift_y),
                            ("literal torus moments", n, y))

        y = signs[1]
        c = rng.randrange(1, unit)
        ap, yp = engine.covariance_transform(a, y, c)
        check_equal((ap, yp), oracle.covariance(a, y, c), ("covariance arithmetic", n))
        if n == 5:
            cpow, scalar_times_c = engine.covariance_transform(unit, unit, c)
            check_equal((cpow, scalar_times_c), oracle.covariance(unit, unit, c),
                        ("identity coordinates", n, engine.t))
            check_equal(scalar_times_c, c, "field identity times c")
        with WelchDoublingEngine(n, a_bits=ap, period_type=engine.t) as changed:
            check_equal(changed.residues(yp), engine.residues(y), ("covariance moments", n))
            check_equal(changed.support(yp), True, ("covariance support", n))

        if n == 251:
            # Confirm both dispatchable support kernels for dense entries and
            # check the same rejection stream using the 16-worker path.
            draw = engine.sample_born(Random(671))
            residues = engine.residues(y)
            for backend in ("ntt", "packed"):
                with WelchDoublingEngine(n, a, 16, support_backend=backend) as parallel:
                    check_equal(parallel.residues(y), residues, ("1T/16T moments", backend))
                    for s, label in signs.items():
                        check_equal(parallel.support(label), bool(s), ("1T/16T support", backend))
                    check_equal(parallel.sample_born(Random(671)), draw, ("1T/16T Born", backend))

        with WelchDoublingEngine(n, a_bits=unit, period_type=engine.t) as scalar:
            for bit in (0, 1):
                y = unit*bit
                expected = ref.subfield_oracle(n, bit)
                check_equal(scalar.walsh(y), expected*scale, ("subfield signed", n, bit))
                check_equal(scalar.support(y), bool(expected), ("subfield support", n, bit))
        with WelchDoublingEngine(n, a_bits=0, period_type=engine.t) as linear:
            labels = range(1 << n) if n <= 11 else (0, 1, unit)
            for y in labels:
                check_equal(linear.walsh(y), (1 << n) if y == 0 else 0, ("linear Walsh", n, y))
                check_equal(linear.support(y), y == 0, ("linear support", n, y))
            for y in (0, 1, unit):
                check_equal(linear.residues(y), (int(y == 0), 0, 0), ("linear moments", n))
                if n == 5:
                    beta = ring.lift(oracle.embed(ring, y))
                    check_equal(ref.raw_divided(ring, 0, beta), (0, 0), ("direct linear moments", y))
            check_equal(linear.sample_born(rng), (0, 0), ("linear Born", n))
        duration = perf_counter()-start
        print(f"n={n}, type {engine.t}, p={engine.p} passed ({duration:.2f} s).", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-10m-plan", action="store_true",
                      help="verify 10M schedules, certificate, integer bounds and memory without spectra")
    mode.add_argument("--verify-workers", action="store_true", help="compare 1/4/16/32/64 workers at n=251")
    mode.add_argument("--verify-checkpoint", type=int, choices=(251, 9995),
                      help="interrupt a level run and resume in a new engine")
    parser.add_argument("--dense", action="store_true",
                        help="use full-size nonconstant inputs for --verify-checkpoint 9995 on a compute node")
    mode.add_argument("--scale", type=int, choices=(9995, 100001, 1000001),
                        help="run one live scale suite instead of the small-width suite")
    parser.add_argument("--million-levels", type=int, default=6,
                        help="number of signed levels for the million-qubit profile")
    parser.add_argument("--million-full-signed", action="store_true",
                        help="run a full signed evaluation and covariance at one million")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so reference and scale assertions are enabled")
    if args.dense and args.verify_checkpoint != 9995:
        parser.error("--dense requires --verify-checkpoint 9995")
    if args.verify_10m_plan:
        from doubling_engine._memory import verify_10m_plan
        verify_10m_plan()
    elif args.verify_workers:
        check_worker_counts()
    elif args.verify_checkpoint:
        check_checkpoint(args.verify_checkpoint, dense=args.dense)
    elif args.scale:
        from doubling_engine.benchmark import run_scale
        run_scale(args.scale, million_levels=args.million_levels,
                  million_full_signed=args.million_full_signed)
    else:
        check_schedule()
        for n in (5, 7, 9, 11, 23, 29, 35, 53, 89, 113, 251):
            check_width(n)
        # Same degree with a larger explicit even type and a different prime.
        check_width(5, 6)
        print("All small-width, direct spectrum, covariance and determinism checks passed.")


if __name__ == "__main__":
    main()
