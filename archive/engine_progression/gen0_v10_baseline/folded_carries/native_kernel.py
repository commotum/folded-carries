"""Optional C++17 native execution for indexed folded-carry graphs and direct oracles.

Uses only the Python standard library (ctypes + array) and compiles carry_kernel.cpp
on first use into a local shared library next to this module.
"""

from array import array
import ctypes as ct
from functools import lru_cache
from itertools import product
from math import comb, prod
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MASK64 = (1 << 64) - 1


@lru_cache(maxsize=1)
def library():
    """Compile (if needed) and return the C++17 carry_kernel shared library, or None."""
    source = HERE / "carry_kernel.cpp"
    out = HERE / "_carry_kernel.so"
    if not out.exists() or out.stat().st_mtime_ns < source.stat().st_mtime_ns:
        compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
        if compiler is None:
            return None
        tmp = HERE / f"_carry_kernel.{os.getpid()}.so"
        subprocess.run(
            [compiler, "-std=c++17", "-O3", "-shared", "-fPIC", str(source), "-o", str(tmp)],
            check=True,
            env={**os.environ, "TMPDIR": str(HERE)},
        )
        tmp.replace(out)
    lib = ct.CDLL(str(out))
    lib.plan_graph.restype = ct.c_void_p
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


class NativeGraph:
    """Packed C++17 contraction graph for a DigitGraph."""

    def __init__(self, graph):
        lib = library()
        if lib is None:
            raise RuntimeError("C++17 compiler unavailable for native kernel")
        self.desc, self.edges, self.factors = array("i"), array("I"), array("Q")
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
                for s, d, p, f in edges:
                    if f not in ids:
                        ids[f] = len(ids)
                        self.factors.extend((f & MASK64, (f >> 64) & MASK64))
                    self.edges.extend((s, d, remap[i][p], ids[f]))
        self.run_native = lib.carry_run

    def run(self, ring, powers, J):
        scalar = all(max(layer) <= ring.mask for layer in powers)
        data = array("Q")
        for layer, indices in zip(powers, self.indices):
            for i in indices:
                x = layer[i]
                for _ in range(ring.n):
                    v = x & ring.mask
                    data.extend((v & MASK64, v >> 64))
                    x >>= ring.stride
        out = array("Q", [0]) * (2 * ring.n * (J + 1))
        lower = array("i", ring.lower)
        self.run_native(
            ring.n,
            J,
            ring.p,
            len(lower),
            addr(lower),
            len(self.desc) // 6,
            addr(self.desc),
            addr(self.edges),
            addr(self.factors),
            addr(data),
            addr(out),
            int(scalar),
        )
        coeff = [(a | (b << 64)) & ring.mask for a, b in zip(out[::2], out[1::2])]
        return [ring.pack(coeff[j : j + ring.n]) for j in range(0, len(coeff), ring.n)]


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
    graph.factors = array("Q")
    for u in range(J + 1):
        for k in range(J + 1):
            f = comb(u + k, k) if u + k <= J else 0
            graph.factors.extend((f & MASK64, (f >> 64) & MASK64))
    graph.run_native = lib.carry_run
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
