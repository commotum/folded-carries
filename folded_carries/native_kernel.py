"""Optional C++17 native execution for folded-carry graphs, rings, lifting, and GF(2) inversion.

Uses only the Python standard library (ctypes + array) and compiles carry_kernel.cpp
on first use into a local shared library next to this module.
"""

from array import array
import ctypes as ct
from functools import lru_cache
from itertools import accumulate, islice, product
from math import comb, prod
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Lock

from .welch_automaton import degree_caps, welch_layers

HERE = Path(__file__).resolve().parent
MASK64 = (1 << 64) - 1


@lru_cache(maxsize=1)
def library():
    """Compile (if needed) and return the C++17 carry_kernel shared library, or None."""
    if os.environ.get("FOLDED_CARRIES_DISABLE_NATIVE") == "1":
        return None
    source = HERE / "carry_kernel.cpp"
    out = HERE / "_carry_kernel.so"
    inputs = [source, *HERE.glob("*.hpp")]
    try:
        latest = max(p.stat().st_mtime_ns for p in inputs)
        if out.is_file() and out.stat().st_mtime_ns >= latest:
            try:
                return _bind_library(ct.CDLL(str(out)))
            except (OSError, AttributeError):
                # A prebuilt library can have a newer timestamp but an older ABI.
                pass
        compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
        if compiler is None:
            return None
        with TemporaryDirectory(prefix="_carry_kernel_", dir=HERE) as build:
            built = Path(build) / out.name
            subprocess.run(
                [
                    compiler,
                    "-std=c++17",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-shared",
                    "-fPIC",
                    str(source),
                    "-o",
                    str(built),
                ],
                check=True,
                env={**os.environ, "TMPDIR": build},
            )
            lib = _bind_library(ct.CDLL(str(built)))
            built.replace(out)
            return lib
    except (OSError, AttributeError, subprocess.CalledProcessError):
        return None


def _bind_library(lib):
    i, ptr = ct.c_int, ct.c_void_p
    word_ptr = ct.POINTER(ct.c_uint64)

    # Track 1C: 64-bit word-packed GF(2) inversion
    lib.gf2_invert_matrix.argtypes = [ct.c_size_t, word_ptr, word_ptr]
    lib.gf2_invert_matrix.restype = i

    # Track 2A: direct O(n) Welch constant-box automaton planner
    lib.welch_plan_graph.argtypes = [i, i]
    lib.welch_plan_graph.restype = ptr
    lib.welch_recipe_counts.argtypes = [i, i, i, ptr]
    lib.welch_recipe_counts.restype = None
    lib.welch_recipe_export.argtypes = [i, i, i, ptr, ptr]
    lib.welch_recipe_export.restype = None
    for name in ("welch_plan_counts", "welch_plan_factor_pairs"):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = [ptr, ptr], None
    lib.welch_plan_free.argtypes, lib.welch_plan_free.restype = [ptr], None
    lib.welch_plan_pack_and_free.argtypes = [ptr, i] + [ptr] * 5 + [i]
    lib.welch_plan_pack_and_free.restype = None

    # Track 2B: arbitrary-L / NTT carry contraction and native slot power evaluation
    run_args = [i, i, i, i, ptr, i, ptr, ptr, i, ptr, ptr, ptr, i]
    eval_args = [i, i, i, ptr, i, i] + [ptr] * 15
    for fn, args in (
        (lib.carry_run_wide, run_args),
        (lib.carry_slot_precision, [i, i, i, i, ptr, ptr, i, ptr, i, ptr, ptr, ptr]),
        (lib.carry_eval_and_run_wide, [i, i, i, i, ptr, i, ptr, ptr, i, ptr,
            i, i, ct.POINTER(ptr), ptr, ptr, i] + [ptr] * 12 + [i, ptr, ptr, i]),
        (lib.carry_run_wide_mode, run_args + [i]),
        (lib.eval_slot_powers_wide, eval_args),
        (lib.eval_slot_powers_wide_limbs, eval_args + [i]),
    ):
        fn.argtypes = args
        fn.restype = i

    # Track 2C: precision-ramped Teichmuller lifting and conjugates
    lib.teich_ctx_new.argtypes = [i, i, ptr, i]
    lib.teich_ctx_new.restype = ptr
    lib.teich_ctx_free.argtypes = [ptr]
    lib.teich_ctx_free.restype = None
    lib.teich_error.argtypes = []
    lib.teich_error.restype = ct.c_char_p
    for routine in (lib.teich_lift_wide, lib.teich_conjugates_wide):
        routine.argtypes = [ptr, ptr, i, ptr]
        routine.restype = i
    lib.teich_pack_row_wide.argtypes = [ptr, i, i, ct.c_size_t, ptr, ct.c_size_t]
    lib.teich_pack_row_wide.restype = i

    # Legacy generic planner and direct streaming oracle
    lib.plan_graph.restype = ptr
    lib.plan_pack_and_free.restype = ct.c_uint64
    lib.direct_power_walsh.restype = ct.c_int64
    lib.direct_power_walsh.argtypes = [
        ct.c_uint32,
        ct.c_uint64,
        ct.c_uint64,
        ct.c_uint64,
        ct.c_uint64,
        ct.c_uint64,
    ]
    return lib


def addr(a):
    return ct.c_void_p(a.buffer_info()[0])


def invert_matrix(columns):
    """Invert packed binary columns, returning None when native code is unavailable."""
    lib = library()
    if lib is None:
        return None
    n = len(columns)
    stride = ((n + 63) // 64) * 8
    matrix = array("Q")
    matrix.frombytes(b"".join(int.to_bytes(v, stride, "little") for v in columns))
    if sys.byteorder != "little":
        matrix.byteswap()
    result = array("Q", [0]) * len(matrix)
    words = ct.c_uint64 * (n * (stride // 8))
    if not lib.gf2_invert_matrix(n, words.from_buffer(matrix), words.from_buffer(result)):
        raise ValueError("singular coordinate change")
    if sys.byteorder != "little":
        result.byteswap()
    data = memoryview(result).cast("B")
    return [int.from_bytes(data[i * stride : (i + 1) * stride], "little") for i in range(n)]


class NativeTeichContext:
    """Reusable native lift workspace for the monic modulus with the given lower exponents."""

    _handle = None

    def __init__(self, n, L, lower):
        if not (0 < n < 1 << 31 and 0 < L < 1 << 31):
            raise ValueError("n and L must be positive C int dimensions")
        self._lib = library()
        if self._lib is None:
            raise RuntimeError("native Teichmüller kernel unavailable")
        self.n, self.L = n, L
        self.words = n * ((L + 63) // 64)
        self._input = array("Q", [0]) * ((n + 63) // 64)
        self._lock = Lock()
        exponents = array("i", lower)
        self._handle = self._lib.teich_ctx_new(n, L, addr(exponents), len(exponents))
        if not self._handle:
            raise ValueError(self._lib.teich_error().decode())

    def __copy__(self):
        raise TypeError("a native Teichmüller context owns a unique workspace")

    def __deepcopy__(self, memo):
        return self.__copy__()

    def close(self):
        """Release native memory. Multiple calls are safe."""
        with self._lock:
            if self._handle:
                self._lib.teich_ctx_free(self._handle)
                self._handle = None

    def __del__(self):
        if self._handle:
            self.close()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()

    def _run(self, c, routine, size):
        if not isinstance(c, int) or not 0 <= c < 1 << self.n:
            raise ValueError("bit mask outside the register")
        with self._lock:
            if not self._handle:
                raise RuntimeError("native Teichmüller context is closed")
            for i in range(len(self._input)):
                self._input[i] = c & MASK64
                c >>= 64
            out = array("Q", [0]) * size
            if routine(self._handle, addr(self._input), len(self._input), addr(out)):
                raise RuntimeError(self._lib.teich_error().decode())
        return out

    def lift_limbs(self, c):
        """Return n*ceil(L/64) coefficient-major uint64 limbs."""
        return self._run(c, self._lib.teich_lift_wide, self.words)

    def conjugates_limbs(self, c):
        """Return n consecutive lifts, in Frobenius orbit order starting at c."""
        return self._run(c, self._lib.teich_conjugates_wide, self.n * self.words)

    def _pack_rows(self, limbs, stride):
        row = array("Q", [0]) * ((self.n * stride + 63) // 64)
        start, dest = limbs.buffer_info()[0], addr(row)
        packed = []
        for i in range(0, len(limbs), self.words):
            if self._lib.teich_pack_row_wide(start + 8 * i, self.n, self.L, stride, dest, len(row)):
                raise ValueError(self._lib.teich_error().decode())
            if sys.byteorder == "big":
                row.byteswap()
            packed.append(int.from_bytes(row, "little"))
        return packed

    def lift_packed(self, c, stride):
        return self._pack_rows(self.lift_limbs(c), stride)[0]

    def conjugates_packed(self, c, stride):
        return self._pack_rows(self.conjugates_limbs(c), stride)


def _pack_factors(factors):
    """Pack exact nonnegative factors without tying graph storage to a query precision."""
    width = max(1, (max(factors, default=0).bit_length() + 63) // 64)
    if width == 1:
        return width, array("Q", factors)
    packed = array("Q")
    for f in factors:
        packed.extend((f >> (64 * k)) & MASK64 for k in range(width))
    return width, packed


def pack_elements(ring, elements):
    """Adapt legacy Kronecker integers to RingRL words at the Python boundary."""
    width = (ring.p + 63) // 64
    out = array("Q")
    scalar_tail = array("Q", [0]) * ((ring.n - 1) * width)
    for x in elements:
        if x <= ring.mask:
            out.extend((x >> (64 * k)) & MASK64 for k in range(width))
            out.extend(scalar_tail)
            continue
        raw = x.to_bytes((x.bit_length() + 7) // 8, "little")
        for j in range(ring.n):
            offset, shift = divmod(j * ring.stride, 8)
            stop = offset + ((shift + ring.p + 7) // 8)
            coeff = (int.from_bytes(raw[offset:stop], "little") >> shift) & ring.mask
            if width == 1:
                out.append(coeff)
            else:
                out.extend((coeff >> (64 * k)) & MASK64 for k in range(width))
    return out


def _little_endian_bytes(words):
    if sys.byteorder != "little":
        words = array("Q", words)
        words.byteswap()
    return memoryview(words).cast("B")


def unpack_elements(ring, words):
    """Adapt canonical native output to the older DigitGraph.run result format."""
    width = 8 * ((ring.p + 63) // 64)
    raw = _little_endian_bytes(words)
    size = ring.n * width
    return [
        ring.pack(
            int.from_bytes(raw[k : k + width], "little")
            for k in range(start, start + size, width)
        )
        for start in range(0, len(raw), size)
    ]


def scalar_moments(ring, words):
    """Check descent and read just the scalar coefficient of each native moment."""
    width = 8 * ((ring.p + 63) // 64)
    size = ring.n * width
    raw = _little_endian_bytes(words)
    zero_tail = bytes(size - width)
    scalars = []
    for k in range(0, len(raw), size):
        if raw[k + width : k + size] != zero_tail:
            raise ArithmeticError("moment did not descend to the scalar subring")
        scalars.append(int.from_bytes(raw[k : k + width], "little"))
    return scalars


class NativeGraph:
    """Packed C++17 contraction graph for a DigitGraph (supports arbitrary precision L)."""

    def __init__(self, graph):
        lib = library()
        if lib is None:
            raise RuntimeError("C++17 compiler unavailable for native kernel")
        self.desc, self.edges = array("i"), array("I")
        self.indices = [
            sorted({edge[2] for path in graph.graphs for edge in path[i][1]})
            for i in range(len(graph.recipes))
        ]
        remap = [{p: j for j, p in enumerate(row)} for row in self.indices]
        ids = {}
        for path in graph.graphs:
            offset = 0
            for i, (size, edges) in enumerate(path):
                num = len(self.indices[i])
                self.desc.extend((i == 0, i + 1 == len(path), size, len(edges), offset, num))
                offset += num
                for src, dst, p, f in edges:
                    if f < 0:
                        raise ValueError("graph edge factors must be nonnegative")
                    self.edges.extend((src, dst, remap[i][p], ids.setdefault(f, len(ids))))
        self.factor_W, self.factors = _pack_factors(ids)
        self.run_native = lib.carry_run_wide

    def run_from_limbs(self, ring, local_powers_buf, J, scalar=False):
        """Contract flat array('Q') powers and return (J+1)*n*ceil(L/64) words.

        Powers appear in slot order, in each slot's self.indices order. Set
        scalar only if every power is in the scalar subring.
        """
        if not (1 <= ring.n < 2**31 and 1 <= ring.p < 2**31 and 0 <= J < 2**31):
            raise ValueError("n, L and J must fit the native graph ABI")
        lib = library()
        if lib is None:
            raise RuntimeError("C++17 compiler unavailable for native kernel")
        words = ring.n * ((ring.p + 63) // 64)
        if not isinstance(local_powers_buf, array) or local_powers_buf.typecode != "Q":
            raise TypeError("local powers must be a flat array('Q')")
        if (
            local_powers_buf.itemsize != 8
            or len(local_powers_buf) != sum(map(len, self.indices)) * words
        ):
            raise ValueError("local power buffer shape does not match graph and ring")
        lower = array("i", ring.lower)
        out = array("Q", [0]) * ((J + 1) * words)
        rc = lib.carry_run_wide(
            ring.n,
            J,
            ring.p,
            len(lower),
            addr(lower),
            len(self.desc) // 6,
            addr(self.desc),
            addr(self.edges),
            self.factor_W,
            addr(self.factors),
            addr(local_powers_buf),
            addr(out),
            int(scalar),
        )
        if rc:
            raise ValueError("native carry contraction failed for the supplied graph and ring")
        return out

    def run(self, ring, powers, J):
        if hasattr(self, "factor_pairs"):
            if J != self.J or len(powers) != self.h:
                raise ValueError("degree or power table does not match the Welch plan")
            int_max = (1 << 31) - 1
            if (
                library() is None
                or not (1 <= ring.n <= int_max and 1 <= ring.p <= int_max and 0 <= J <= int_max)
                or len(self.desc) // 6 > int_max
            ):
                return self._run_welch_python(ring, powers, J)
        selected = [layer[i] for layer, ids in zip(powers, self.indices) for i in ids]
        scalar = all(x <= ring.mask for x in selected)
        data = pack_elements(ring, selected)
        return unpack_elements(ring, self.run_from_limbs(ring, data, J, scalar))

    def _run_welch_python(self, ring, powers, J):
        """Contract packed Welch edges in pure Python when native execution is unavailable."""
        scalar = all(max(layer) <= ring.mask for layer in powers)
        local = [[row[r] for r in ids] for row, ids in zip(powers, self.indices)]
        pairs = iter(self.factor_pairs)
        factors = [comb(j, k) & ring.mask for j, k in zip(pairs, pairs)]
        moments = [0] * (J + 1)
        words = iter(self.edges)
        edges = zip(words, words, words, words)
        for layer in range(0, len(self.desc), 6):
            first, last, size, count, _, _ = self.desc[layer : layer + 6]
            if first:
                prev = [1]
            nxt = moments if last else [0] * size
            values = local[layer // 6 % self.h]
            if scalar:
                for src, dst, power, factor in islice(edges, count):
                    nxt[dst] = (nxt[dst] + prev[src] * values[power] * factors[factor]) & ring.mask
            else:
                for src, dst, power, factor in islice(edges, count):
                    term = ring.mul(prev[src], values[power])
                    nxt[dst] = ring.add(nxt[dst], ring.scale(term, factors[factor]))
            prev = nxt
        return moments


def _pack_welch_python(graph, h, s):
    """Build packed Welch output directly when the C++ kernel is unavailable."""
    graph.desc, graph.edges = array("i"), array("I")
    graph.factor_pairs = array("I")
    graph.num_starts = graph.live_states = 0
    used, factors = [set() for _ in range(h)], {}
    factor_vals = []
    for slot, sources, size, edges in welch_layers(h, s):
        graph.num_starts += slot == 0
        graph.live_states += sources
        graph.desc.extend((slot == 0, slot == h - 1, size, len(edges), 0, 0))
        for src, dst, recipe, j, k in edges:
            used[slot].add(recipe)
            value = comb(j, k)
            factor = factors.get(value)
            if factor is None:
                factors[value] = factor = len(factors)
                factor_vals.append(value)
                graph.factor_pairs.extend((j, k))
            graph.edges.extend((src, dst, recipe, factor))

    graph.factor_W, graph.factors = _pack_factors(factor_vals)
    graph.indices = list(map(sorted, used))
    graph.slot_offsets = list(accumulate(map(len, graph.indices), initial=0))
    ranks = [{r: i for i, r in enumerate(row)} for row in graph.indices]
    pos = 0
    for layer in range(0, len(graph.desc), 6):
        slot = layer // 6 % h
        graph.desc[layer + 4] = graph.slot_offsets[slot]
        graph.desc[layer + 5] = len(graph.indices[slot])
        end = pos + 4 * graph.desc[layer + 3]
        for p in range(pos + 2, end, 4):
            graph.edges[p] = ranks[slot][graph.edges[p]]
        pos = end


def plan_welch_native(h, s):
    """Return the packed O(n) Welch graph, independently of contraction precision.

    s=0 plans support and s=1 plans signed evaluation. Uses factor_W = 1 whenever
    every interned binomial factor fits in 64 bits (all n <= ~9,600) so wide
    contraction hits the fast word-factor and spectral-batching paths.
    """
    degree_caps(h, s)
    if h + 2 + s > (1 << 31) - 1:
        raise OverflowError("terminal moment array exceeds the int32 layer descriptor")
    lib = library()
    graph = NativeGraph.__new__(NativeGraph)
    graph.h, graph.J = h, h + 1 + s
    graph.run_native = lib.carry_run_wide if lib is not None else None
    if lib is None:
        _pack_welch_python(graph, h, s)
        return graph

    plan = lib.welch_plan_graph(h, s)
    if not plan:
        raise MemoryError("unable to allocate the packed Welch graph")
    try:
        counts = array("Q", [0]) * 7
        lib.welch_plan_counts(plan, addr(counts))
        starts, edges, live, num_factors, num_indices, _, _ = counts
        graph.num_starts, graph.live_states = starts, live
        graph.desc = array("i", [0]) * (6 * h * starts)
        graph.edges = array("I", [0]) * (4 * edges)
        factors_128 = array("Q", [0]) * (2 * num_factors)
        graph.factor_pairs = array("I", [0]) * (2 * num_factors)
        index_counts = array("i", [0]) * h
        indices = array("i", [0]) * num_indices
        lib.welch_plan_factor_pairs(plan, addr(graph.factor_pairs))
        buffers = tuple(map(addr, (graph.desc, graph.edges, factors_128, index_counts, indices)))
    except BaseException:
        lib.welch_plan_free(plan)
        raise
    lib.welch_plan_pack_and_free(plan, h, *buffers, 0)
    # Compact factors to single uint64 limbs when all high words vanish (valid for C(j,6) < 2^128).
    if h > 2_500_000:
        pairs = iter(graph.factor_pairs)
        graph.factor_W, graph.factors = _pack_factors([comb(j, k) for j, k in zip(pairs, pairs)])
    elif all(hi == 0 for hi in factors_128[1::2]):
        graph.factor_W = 1
        graph.factors = array("Q", factors_128[::2])
    else:
        graph.factor_W = 2
        graph.factors = factors_128
    graph.slot_offsets = list(accumulate(index_counts, initial=0))
    graph.indices = [
        list(indices[a:b]) for a, b in zip(graph.slot_offsets, graph.slot_offsets[1:])
    ]
    return graph


def plan_small_dimensions(h, b, delta, J, ranges, extrema, bins, recipe_sizes, vectors):
    """Plan and pack a b<=2 folded-carry graph entirely inside the C++17 kernel."""
    lib = library()
    if lib is None:
        return None
    if J < 1 or prod(len(r) for r in ranges) > 10_000_000:
        return None
    starts = array("i")
    for coords in product(*ranges):
        starts.extend(coords if b == 2 else (*coords, 0))
    entries, offsets = array("i"), array("i", [0])
    layer_cache = {}
    for layer in bins:
        lid = id(layer)
        chunk = layer_cache.get(lid)
        if chunk is None:
            chunk = array("i")
            for group in layer.values():
                for k, v, p in group:
                    chunk.extend((v[0], v[1] if b == 2 else 0, k, p))
            layer_cache[lid] = chunk
        entries.extend(chunk)
        offsets.append(len(entries) // 4)
    boxes = array("i", [0])
    vec_offsets, vecs = array("i", [0]), array("i")
    for row in vectors:
        for v in row:
            vecs.extend((v[0], v[1] if b == 2 else 0))
        vec_offsets.append(len(vecs) // 2)
    plan = ct.c_void_p(
        lib.plan_graph(
            h,
            b,
            delta,
            J,
            len(starts) // 2,
            addr(starts),
            addr(offsets),
            addr(entries),
            addr(boxes),
            addr(vec_offsets),
            addr(vecs),
        )
    )
    counts = array("Q", [0]) * 4
    lib.plan_counts(plan, addr(counts))
    num, edges, reached, candidates = map(int, counts)

    max_per_slot = max(recipe_sizes) + 1
    desc = array("i", [0]) * (6 * h * num)
    packed_edges = array("I", [0]) * (4 * edges)
    index_counts = array("i", [0]) * h
    indices_flat = array("i", [0]) * (h * max_per_slot)
    live = int(
        lib.plan_pack_and_free(
            plan,
            h,
            J,
            addr(desc),
            addr(packed_edges),
            addr(index_counts),
            addr(indices_flat),
            max_per_slot,
        )
    )
    graph = NativeGraph.__new__(NativeGraph)
    graph.indices = [
        list(indices_flat[i * max_per_slot : i * max_per_slot + index_counts[i]])
        for i in range(h)
    ]
    graph.desc = desc
    graph.edges = packed_edges
    factors = [comb(u + k, k) if u + k <= J else 0 for u in range(J + 1) for k in range(J + 1)]
    graph.factor_W, graph.factors = _pack_factors(factors)
    graph.run_native = lib.carry_run_wide
    return graph, num, live, reached, edges, candidates


def primitive_element(field):
    """Find the smallest multiplicative generator of GF(2^n)*."""
    q = (1 << field.degree) - 1
    factors = []
    r = q
    d = 2
    while d * d <= r:
        if r % d == 0:
            factors.append(d)
            while r % d == 0:
                r //= d
        d += 1
    if r > 1:
        factors.append(r)
    for g in range(2, q + 1):
        if all(field.pow(g, q // p) != 1 for p in factors):
            return g
    return 1


def direct_power_walsh(field, a, d, y):
    """Exact streaming C++17 brute-force Walsh integer W_n(a, y) = sum_x (-1)^{Tr(a x^d) + <x, y>}.

    Requires positive exponent d >= 1 and 1 <= n <= 62 (so x = 0 contributes 0^d = 0 -> +1
    and signed int64 accumulation cannot overflow).
    """
    lib = library()
    if lib is None:
        raise RuntimeError("C++17 compiler unavailable for direct native oracle")
    n = field.degree
    if not (1 <= n <= 62):
        raise ValueError(f"direct_power_walsh requires 1 <= n <= 62, got n={n}")
    if type(d) is not int or d < 1:
        raise ValueError(f"direct_power_walsh requires positive integer exponent d >= 1, got {d!r}")
    limit = 1 << n
    if type(a) is not int or not (0 <= a < limit):
        raise ValueError("coefficient a outside field register")
    if type(y) is not int or not (0 <= y < limit):
        raise ValueError("frequency y outside physical register")
    g = primitive_element(field)
    step = field.pow(g, d)
    trace_mask = sum(field.trace(field.mul(a, 1 << i)) << i for i in range(n))
    return int(lib.direct_power_walsh(n, field.modulus, g, step, trace_mask, y))
