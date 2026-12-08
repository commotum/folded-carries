"""Audit the serialized native schedule and size its numerical buffers without executing it."""

from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import ctypes
import sys


@dataclass
class _Shape:
    joins: list
    recipe_nodes: list
    recipe_widths: list
    recipes: tuple
    bulk_fan_in: Counter
    terminal_fan_in: tuple


def _inspect(n, signed, plan):
    """Walk the actual ABI words. Check all register addresses and lengths."""
    w = plan.words
    if w.typecode != "i" or w.itemsize != 4:
        raise ValueError("expected int32_t schedule")
    levels, bulk, seam, total = w[:4]
    pos = 4
    recipe_nodes, recipe_widths = [], []
    setup_products = 0
    for count, letters in ((bulk, 4), (seam, 6)):
        prefixes = {()}
        for _ in range(count):
            valuation, *mult = w[pos:pos+letters+1]
            pos += letters+1
            if (len(mult) != letters or not all(0 <= x <= 3 for x in mult)
                    or sum(x >= 2 for x in mult) != valuation or valuation > int(signed)):
                raise ValueError("invalid recipe")
            seq = tuple(i for i, m in enumerate(mult) for _ in range(m))
            prefixes.update(seq[:i] for i in range(1, len(seq)+1))
            setup_products += 3 in mult
        counts = Counter(map(len, prefixes))
        recipe_nodes.append(len(prefixes))
        recipe_widths.append(max(counts.values()))
        setup_products += sum(c for d, c in counts.items() if d >= 2)

    live, joins, hist, last = {}, [], Counter(), 0
    for level in range(levels):
        length, left, right, dests = w[pos:pos+4]
        pos += 4
        seed = level == 0
        valid_split = ((length, left, right) == (1, 0, 0) if seed else
                       left == last and right in (1, last) and left+right == length)
        if dests <= 0 or not valid_split:
            raise ValueError("invalid binary addition chain")
        products = 0
        ids_a, ids_b = set(), set()
        for _ in range(dests):
            fan = w[pos]
            pos += 1
            end = pos + fan*(1 if seed else 2)
            if fan <= 0 or end > len(w):
                raise ValueError("invalid destination extent")
            if seed:
                if any(i < 0 or i >= bulk for i in w[pos:end]):
                    raise ValueError("invalid seed recipe index")
            else:
                ids_a.update(w[pos:end:2])
                ids_b.update(w[pos+1:end:2])
                hist[fan] += 1
                products += fan
            pos = end
        if not seed:
            if min(ids_a) < 0 or max(ids_a) >= live[left] or min(ids_b) < 0 or max(ids_b) >= live[right]:
                raise ValueError("operand index outside previous block")
            joins.append((length, live[left], dests, len(ids_a)+len(ids_b)))
        live[length] = dests
        last = length
        if plan.levels[level] != (length, dests, products):
            raise ValueError("inconsistent level statistics")
    wires = w[pos]
    pos += 1
    fans = [0]*(1+int(signed))
    for _ in range(wires):
        slot, val, recipe, ai, bi = w[pos:pos+5]
        pos += 5
        if (not 0 <= slot < len(fans) or not 0 <= val <= int(signed)
                or not 0 <= recipe < seam or not -1 <= ai < live[last]
                or not -1 <= bi < live[last] or max(ai, bi) < 0):
            raise ValueError("invalid terminal wire")
        fans[slot] += 1
    bulk_products = sum(fan*c for fan, c in hist.items())
    if (last != (n-1)//2-1 or pos != len(w) or levels != len(plan.levels)
            or bulk_products != plan.bulk_products or total != plan.scheduled_products
            or bulk_products + wires + setup_products + len(fans) != total):
        raise ValueError("schedule count mismatch")
    return _Shape(joins, recipe_nodes, recipe_widths, (bulk, seam), hist, tuple(fans))


@dataclass
class MemoryEstimate:
    phase: str
    components: dict
    reserve_bytes: int

    @property
    def payload_bytes(self):
        return sum(self.components.values())

    @property
    def budget_bytes(self):
        return self.payload_bytes + self.reserve_bytes


def _estimate(phase, components, threads):
    payload = sum(components.values())
    reserve = (256 << 20) + threads*(8 << 20) + (payload+19)//20
    return MemoryEstimate(phase, components, reserve)


def startup_memory(n, p):
    """Layout, two binary inputs, and transient unpacking at the a=0 shortcut."""
    return _estimate("layout", {"layout": 4*(n+p), "unpacking": 2*n,
                                "bits": 16*((n+63)//64)}, 1)


def covariance_memory(n, p):
    half = 4*((1 << (2*p-2).bit_length())//2)
    # Inputs and output bytes of covariance(), compact temporaries and the
    # largest multiply() workspace. Covariance is serial.
    return _estimate("covariance", {"layout": 4*(n+p), "ntt_tables": 5*half,
                                    "packed": 10*8*((n+63)//64), "compact": 8*n,
                                    "cyclic": 3*p, "spectra": 2*half}, 1)


def _packed_scratch(p):
    # Exact recursive allocation in packed_mac / karatsuba, in bytes.
    words = (p+63)//64
    size = 2*words+1
    while words > 8:
        words = (words+1)//2
        size += 4*words
    return 8*size


def evaluation_memory(n, p, threads, signed, plan, other_plan_bytes=0):
    """Upper-bound live numerical payloads, plus explicit process headroom.

    Count every scheduled slot as independently dense and every referenced
    operand as transformed. Equal coordinates, scalar shortcuts, and fewer
    active workers can only reduce the resulting bound. Includes the packed
    backend, setup and terminal stages, even when signed forces NTT.
    """
    shape = _inspect(n, signed, plan)
    half = 4*((1 << (2*p-2).bit_length())//2)
    packed_n = 8*((n+63)//64)
    packed_p = 8*((p+63)//64)
    compact = n if signed else packed_n
    seed = plan.levels[0][1]
    # Budget both input bit vectors, all six letters, and all five NTT tables,
    # including when some of them alias or have yet to be materialized.
    base = {"coset_and_rep": 4*(p+n), "ntt_tables": 5*half,
            "packed_inputs": 2*packed_n, "letters": 6*compact,
            "native_plan": len(plan.words)*4 + other_plan_bytes}
    phases = []

    def add(name, slots=0, spectra=0, workers=0, extra=0):
        phases.append((name, dict(base, compact_blocks=slots*compact,
                                  operand_cache=spectra*max(half, packed_p),
                                  worker_scratch=workers, other_buffers=extra)))

    # For standalone products, x, y and product have p bytes each. Include
    # packed temporaries, compact projection and unpacking even when lifetimes
    # only partially overlap. NTT reuses its left operand for the result.
    multiply = 3*p + n + compact + max(2*half, 3*packed_p + _packed_scratch(p))
    add("input expansion and lift", slots=6, workers=multiply, extra=2*n)
    # Small auto-support jobs can measure both kernels, holding all buffers.
    if not signed and p < 1 << 20:
        add("support calibration", slots=4, workers=3*(half+p+packed_p)+_packed_scratch(p))
    for i, name in enumerate(("bulk recipes", "terminal recipes")):
        resident = 4 if i == 0 else seed + plan.levels[-1][1]
        add(name, slots=resident+shape.recipe_nodes[i]+shape.recipes[i],
            workers=min(threads, shape.recipe_widths[i])*multiply)
    add("seed", slots=4+shape.recipes[0]+seed)
    # Each active destination owns one result compact (counted in dests)
    # plus the compressed projection or shifted linear term. A binary
    # projection can temporarily hold n unpacked bytes alongside its bits.
    projection = compact if signed else n+compact
    dest_scratch = max(half+p, packed_p+_packed_scratch(p)) + projection
    for length, prev, dests, refs in shape.joins:
        resident = prev + (seed if length > 2 else 0)
        add(f"bulk length {length}", slots=resident+dests, spectra=refs,
            workers=min(threads, dests)*dest_scratch)
    # Independent terminal batches can fill the entire worker team even when
    # only Q and T are requested. Reserve both full raw cyclic reductions.
    wires = sum(shape.terminal_fan_in)
    add("terminal", slots=seed+plan.levels[-1][1]+shape.recipes[1]+wires,
        spectra=shape.recipes[1]+wires, workers=threads*(dest_scratch+p+compact),
        extra=len(shape.terminal_fan_in)*p)
    name, components = max(phases, key=lambda entry: sum(entry[1].values()))
    # Large numerical allocations are independently mmap-backed on Linux.
    # Keep a separate, explicit allowance for page rounding, native metadata,
    # caller/runtime, stacks and checkpoint page cache. This is job-planning
    # headroom; the kernel measures RSS and cgroup usage on the running node.
    return _estimate(name, components, threads)


def check_budget(required_bytes, budget_bytes):
    """Reject oversized work before allocating. OS availability is a snapshot."""
    if budget_bytes is not None and required_bytes > budget_bytes:
        raise MemoryError(f"evaluation requires a budget of {required_bytes} bytes, "
                          f"requested budget is {budget_bytes} bytes")
    if sys.platform != "linux":
        return
    import resource
    try:
        meminfo = Path("/proc/meminfo").read_text().splitlines()
    except OSError:
        meminfo = []
    for line in meminfo:
        if line.startswith("MemAvailable:"):
            remaining = int(line.split()[1])*1024
            if required_bytes > remaining:
                raise MemoryError(f"evaluation exceeds available node memory ({remaining} bytes)")
            break
    limit, _ = resource.getrlimit(resource.RLIMIT_AS)
    if limit != resource.RLIM_INFINITY:
        try:
            status = Path("/proc/self/status").read_text().splitlines()
        except OSError:
            status = []
        for line in status:
            if line.startswith("VmSize:"):
                remaining = limit - int(line.split()[1])*1024
                if required_bytes > remaining:
                    raise MemoryError(f"evaluation exceeds remaining RLIMIT_AS ({remaining} bytes)")
                break
    # Check every visible ancestor, including a container's remapped root.
    # Keep existing job usage in the estimate even for resident engine buffers.
    root = Path("/sys/fs/cgroup")
    limits = {(root, "memory.max", "memory.current")}
    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            _, controllers, location = line.split(":", 2)
            if not controllers:
                mount, cap_file, usage_file = root, "memory.max", "memory.current"
            elif "memory" in controllers.split(","):
                mount = root/"memory"
                cap_file, usage_file = "memory.limit_in_bytes", "memory.usage_in_bytes"
            else:
                continue
            limits.add((mount, cap_file, usage_file))
            relative = Path(location.lstrip("/"))
            if ".." not in relative.parts:
                limits.update((mount/p, cap_file, usage_file) for p in (relative, *relative.parents))
        for path, cap_file, usage_file in limits:
            try:
                cap = (path/cap_file).read_text().strip()
                if cap == "max":
                    continue
                remaining = int(cap) - int((path/usage_file).read_text())
            except (OSError, ValueError):
                continue
            if required_bytes > remaining:
                raise MemoryError(f"evaluation exceeds available cgroup memory ({remaining} bytes)")
    except OSError:
        pass


def verify_10m_plan():
    """Certify both ten-million plans without constructing a PeriodRing."""
    from ._schedule import compile_plan
    from .welch_doubling import _native_layout, find_gaussian_period

    n, p, q = 10_000_001, 20_000_003, 3_221_225_473

    def check(test, message):
        if not test:
            raise AssertionError(message)

    def prime(number):
        return number >= 3 and number % 2 and all(number % k for k in range(3, isqrt(number)+1, 2))

    order = p-1
    factors = (11, 909091)
    check(n == 11*909091 and all(prime(v) for v in (*factors, p, q)), "prime factorization")
    residues = tuple(pow(2, order//f, p) for f in factors)
    cert = find_gaussian_period(n)
    check((cert.n, cert.t, cert.p, cert.order, cert.subgroup_generator, cert.prime_divisors,
           cert.residues) == (n, 2, p, order, p-1, factors, (6401120, 4194304)), "certificate")
    witnesses = tuple(pow(2, order//f, p) for f in (2, *factors))
    check(residues == cert.residues and pow(2, order, p) == 1
          and witnesses == (20_000_002, 6_401_120, 4_194_304), "order witnesses")
    check(pow(cert.subgroup_generator, 2, p) == 1 and cert.subgroup_generator != 1,
          "subgroup generator")
    N, M = 1 << 26, 1 << 25
    root = pow(5, (q-1)//N, q)
    check(M < 2*p-1 <= N and (q-1) % N == 0 and root == 247425463
          and pow(root, N//2, q) == q-1 and pow(root, N, q) == 1, "transform root")
    check(_native_layout(p) == (N, M, 161, 5), "native transform sizes and batch caps")
    check(((q-1)//(49*p), (q-1)//(32*p)) == (3, 5), "batch bound")
    check(max(abs(a*b) for a in range(-4, 4) for b in range(-4, 4)) == 16, "digit products")
    check(5*16*p <= (q-1)//2 < 6*16*p, "single-prime exact recovery")
    cache_bytes = 2088*M*4
    check(ctypes.sizeof(ctypes.c_size_t) >= 8 and ctypes.c_size_t(cache_bytes).value == cache_bytes
          and 2088*M == 70061654016 and cache_bytes == 280246616064
          and p*p == 400000120000009 and p*p < 1 << 64, "64-bit index and offset")

    print(f"n={n:,}, p={p:,}, ord_p(2)={order:,}, H generator={p-1:,}, "
          f"order witnesses={witnesses}, N={N:,}, M={M:,}, root={root:,}.")
    print(f"Unsigned cap 3, centered cap 5. Five worst-case products leave "
          f"{(q-1)//2-5*16*p:,} below floor(q/2).")
    plans = (compile_plan(n, False), compile_plan(n))
    for signed in (False, True):
        mode = "signed" if signed else "support"
        plan = plans[int(signed)]
        shape = _inspect(n, signed, plan)
        live = max(slots for _, slots, _ in plan.levels)
        stats = (len(plan.levels), plan.scheduled_products, plan.bulk_products,
                 live, max(shape.bulk_fan_in), shape.terminal_fan_in)
        expected = (35, 265414, 264974, 1044, 31, (42, 205)) if signed else (
                    35, 22292, 22222, 164, 10, (42,))
        check(stats == expected, f"{mode} schedule")
        print(f"{mode}: {stats[0]} levels, {stats[1]:,} scheduled products "
              f"({stats[2]:,} bulk), peak live {live:,}, "
              f"max bulk fan-in {stats[4]}, terminal fan-in {stats[5]}.")
        for threads in (64, 128):
            memory = evaluation_memory(n, p, threads, signed, plan)
            target = {
                (False, 64): 55865892856, (False, 128): 66455828216,
                (True, 64): 313822403647, (True, 128): 324332338495,
            }
            check(memory.payload_bytes == target[signed, threads], "allocation accounting")
            other_bytes = len(plans[int(not signed)].words)*4
            warm = evaluation_memory(n, p, threads, signed, plan, other_bytes)
            check(warm.payload_bytes == memory.payload_bytes+other_bytes, "resident schedules")
            check(warm.budget_bytes < 450_000_000_000, "450 GB node allowance")
            print(f"  {threads} workers, {memory.phase}: {memory.payload_bytes:,} bytes "
                  f"numeric and plan bound + {memory.reserve_bytes:,} reserve = "
                  f"{memory.budget_bytes:,} budget bytes ({memory.budget_bytes/(1 << 30):.3f} GiB), "
                  f"{warm.budget_bytes:,} with both native plans loaded.")
        if signed:
            def batches(cap):
                return (sum(((f+cap-1)//cap)*c for f, c in shape.bulk_fan_in.items()),
                        sum((f+cap-1)//cap for f in shape.terminal_fan_in))
            check(batches(3) == (100488, 83) and batches(5) == (65777, 50), "dense batch counts")
            # The writer streams a byte tag plus at most n data bytes per
            # element, a <=4096-byte JSON header and a 32-byte digest.
            overlap = 2*((n+1)*live+4096+32)
            print(f"  All-dense schedule before simplification: bulk/seam inverse batches "
                  f"{batches(3)} -> {batches(5)}. Two checkpoint files <= {overlap:,} bytes.")
