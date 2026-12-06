// Indexed live-edge contraction in the polynomial basis over Z/(2^L),
// plus native b<=2 folded-carry graph planning and independent direct oracles.
// Unsigned overflow is intentional; projection to L bits commutes with it.
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using wide = unsigned __int128;

struct Edge {
    uint32_t src, dst, power, factor;
};

template <class W>
void contract(int n, int J, int lower_count, const int* lower, int layers,
              const int* desc, const Edge* edges, const uint64_t* factors,
              const uint64_t* packed, uint64_t* out, bool scalar) {
    std::vector<W> moments((J + 1) * n), prev, next, tmp(2 * n), local;
    std::vector<int> degree;
    int edge_offset = 0;
    for (int l = 0; l < layers; l++) {
        const int* d = desc + 6 * l;
        int first = d[0], last = d[1], size = d[2], count = d[3], offset = d[4], num = d[5];
        if (first) {
            prev.assign(n, 0);
            prev[0] = 1;
        }
        if (!last) next.assign(size * n, 0);
        W* dst = last ? moments.data() : next.data();
        if (offset + num > (int)degree.size()) {
            int old = degree.size();
            degree.resize(offset + num);
            local.resize((offset + num) * n);
            for (int j = old; j < offset + num; j++) {
                for (int i = 0; i < n; i++) {
                    int k = j * n + i;
                    local[k] = W(wide(packed[2 * k]) | (wide(packed[2 * k + 1]) << 64));
                    if (local[k]) degree[j] = i;
                }
            }
        }
        for (int e = 0; e < count; e++) {
            Edge edge = edges[edge_offset++];
            const W* a = &prev[edge.src * n];
            const W* b = &local[(offset + edge.power) * n];
            W* c = dst + edge.dst * n;
            const W f = W(wide(factors[2 * edge.factor]) | (wide(factors[2 * edge.factor + 1]) << 64));
            int deg = degree[offset + edge.power];
            if (scalar) {
                c[0] += a[0] * b[0] * f;
                continue;
            }
            if (!deg) {
                W t = b[0] * f;
                for (int i = 0; i < n; i++) c[i] += a[i] * t;
                continue;
            }
            std::fill(tmp.begin(), tmp.end(), 0);
            for (int i = 0; i < n; i++)
                if (a[i])
                    for (int j = 0; j <= deg; j++) tmp[i + j] += a[i] * b[j];
            for (int i = n + deg - 1; i >= n; i--)
                for (int j = 0; j < lower_count; j++) tmp[i - n + lower[j]] -= tmp[i];
            for (int i = 0; i < n; i++) c[i] += tmp[i] * f;
        }
        if (!last) prev.swap(next);
    }
    for (size_t i = 0; i < moments.size(); i++) {
        out[2 * i] = uint64_t(moments[i]);
        out[2 * i + 1] = uint64_t(wide(moments[i]) >> 64);
    }
}

extern "C" void carry_run(int n, int J, int L, int count, const int* lower, int layers,
                          const int* desc, const Edge* edges, const uint64_t* factors,
                          const uint64_t* data, uint64_t* out, int scalar) {
    if (L <= 64)
        contract<uint64_t>(n, J, count, lower, layers, desc, edges, factors, data, out, scalar);
    else
        contract<wide>(n, J, count, lower, layers, desc, edges, factors, data, out, scalar);
}

struct Support {
    int x, y, k, power;
};
struct Arc {
    int src, dst, power, k, used;
};
struct PlanResult {
    std::vector<int> starts, sizes;
    std::vector<Arc> arcs;
    uint64_t reached = 0, candidates = 0;
};

static uint64_t key(int x, int y, int k) {
    return (uint64_t(uint32_t(x) & 0xffffff) << 40) |
           (uint64_t(uint32_t(y) & 0xffffff) << 16) | uint16_t(k);
}

extern "C" void* plan_graph(int h, int b, int delta, int J, int nstart, const int* starts,
                            const int* offsets, const Support* entries, const int* boxes) {
    auto* result = new PlanResult;
    std::vector<std::array<std::vector<Support>, 4>> bins(h);
    std::unordered_map<uint64_t, int> last;
    for (int i = 0; i < h; i++) {
        for (int j = offsets[i]; j < offsets[i + 1]; j++) {
            auto v = entries[j];
            bins[i][(v.x & 1) + 2 * (v.y & 1)].push_back(v);
            if (i == h - 1) last[key(v.x, v.y, v.k)] = v.power;
        }
    }
    for (int s = 0; s < nstart; s++) {
        int x0 = starts[2 * s], y0 = starts[2 * s + 1];
        int tx = (b == 1) ? x0 * (1 << delta) : y0;
        int ty = (b == 1) ? 0 : x0 * (1 << delta);
        std::vector<std::array<int, 3>> states{{x0, y0, 0}}, next;
        std::vector<std::vector<Arc>> history(h);
        for (int i = 0; i < h && !states.empty(); i++) {
            result->reached += states.size();
            std::unordered_map<uint64_t, int> ids;
            int64_t scale = int64_t(1) << (h - 1 - i);
            const int* box = boxes + 4 * (i + 1);
            next.clear();
            for (int src = 0; src < (int)states.size(); src++) {
                auto [x, y, used] = states[src];
                if (i + 1 == h) {
                    for (int k = 0; k <= J - used; k++) {
                        auto it = last.find(key(2 * tx - x, 2 * ty - y, k));
                        if (it != last.end())
                            history[i].push_back({src, used + k, it->second, k, used});
                    }
                    continue;
                }
                for (auto v : bins[i][(x & 1) + 2 * (y & 1)]) {
                    int left = J - used - v.k;
                    if (left < 0) break;
                    int u = (x + v.x) / 2, w = (y + v.y) / 2;
                    int64_t dx = int64_t(tx) * scale - u;
                    int64_t dy = int64_t(ty) * scale - w;
                    if (dx < int64_t(box[0]) * left || dx > int64_t(box[1]) * left ||
                        dy < int64_t(box[2]) * left || dy > int64_t(box[3]) * left)
                        continue;
                    auto [it, inserted] = ids.emplace(key(u, w, used + v.k), (int)next.size());
                    if (inserted) next.push_back({u, w, used + v.k});
                    history[i].push_back({src, it->second, v.power, v.k, used});
                }
            }
            result->candidates += history[i].size();
            states.swap(next);
        }
        if (history.back().empty()) continue;
        std::unordered_map<int, int> dst;
        for (int i = h - 1; i >= 0; i--) {
            auto& row = history[i];
            std::unordered_map<int, int> src;
            size_t write = 0;
            for (auto edge : row) {
                if (i < h - 1) {
                    auto it = dst.find(edge.dst);
                    if (it == dst.end()) continue;
                    edge.dst = it->second;
                }
                edge.src = src.emplace(edge.src, (int)src.size()).first->second;
                row[write++] = edge;
            }
            row.resize(write);
            dst.swap(src);
        }
        result->starts.push_back(s);
        for (auto& row : history) {
            result->sizes.push_back((int)row.size());
            result->arcs.insert(result->arcs.end(), row.begin(), row.end());
        }
    }
    return result;
}

extern "C" void plan_counts(PlanResult* p, uint64_t* a) {
    a[0] = p->starts.size();
    a[1] = p->arcs.size();
    a[2] = p->reached;
    a[3] = p->candidates;
}

// Export packed native edges, per-slot power indices, and layer descriptors directly
// without materializing Python tuples or requiring NumPy.
extern "C" void plan_export(PlanResult* p, int* sizes, Arc* arcs) {
    std::copy(p->sizes.begin(), p->sizes.end(), sizes);
    std::copy(p->arcs.begin(), p->arcs.end(), arcs);
    delete p;
}

extern "C" uint64_t plan_pack_and_free(PlanResult* p, int h, int J,
                                       int* desc_out, Edge* edges_out,
                                       int* index_counts_out, int* indices_out_flat,
                                       int max_indices_per_slot) {
    int num = (int)p->starts.size();
    int total_slices = h * num;
    std::vector<std::vector<int>> slot_ids(h);
    std::vector<int> max_p(h, -1);
    size_t pos = 0;
    for (int s = 0; s < total_slices; s++) {
        int slot = s % h;
        int sz = p->sizes[s];
        for (int e = 0; e < sz; e++) {
            int pw = p->arcs[pos + e].power;
            if (pw > max_p[slot]) max_p[slot] = pw;
        }
        pos += sz;
    }
    std::vector<std::vector<int>> remap(h);
    std::vector<int> slot_offsets(h + 1, 0);
    for (int i = 0; i < h; i++) {
        if (max_p[i] >= 0) remap[i].assign(max_p[i] + 1, -1);
    }
    pos = 0;
    for (int s = 0; s < total_slices; s++) {
        int slot = s % h;
        int sz = p->sizes[s];
        for (int e = 0; e < sz; e++) {
            int pw = p->arcs[pos + e].power;
            if (remap[slot][pw] == -1) remap[slot][pw] = 1;
        }
        pos += sz;
    }
    for (int i = 0; i < h; i++) {
        int count = 0;
        for (int pw = 0; pw <= max_p[i]; pw++) {
            if (remap[i][pw] == 1) {
                remap[i][pw] = count;
                if (count < max_indices_per_slot) {
                    indices_out_flat[i * max_indices_per_slot + count] = pw;
                }
                count++;
            }
        }
        index_counts_out[i] = count;
        slot_offsets[i + 1] = slot_offsets[i] + count;
    }
    uint64_t live = 0;
    pos = 0;
    for (int s = 0; s < total_slices; s++) {
        int slot = s % h;
        int sz = p->sizes[s];
        int max_src = 0, max_dst = 0;
        for (int e = 0; e < sz; e++) {
            const Arc& a = p->arcs[pos + e];
            if (a.src > max_src) max_src = a.src;
            if (a.dst > max_dst) max_dst = a.dst;
            edges_out[pos + e] = {
                uint32_t(a.src),
                uint32_t(a.dst),
                uint32_t(remap[slot][a.power]),
                uint32_t(a.used * (J + 1) + a.k),
            };
        }
        live += uint64_t(max_src) + 1;
        int dst_size = (slot + 1 == h) ? (J + 1) : (max_dst + 1);
        int* d = desc_out + 6 * s;
        d[0] = (slot == 0) ? 1 : 0;
        d[1] = (slot + 1 == h) ? 1 : 0;
        d[2] = dst_size;
        d[3] = sz;
        d[4] = slot_offsets[slot];
        d[5] = index_counts_out[slot];
        pos += sz;
    }
    delete p;
    return live;
}

// Independent direct-sum baselines (never called by the arithmetic engine).
extern "C" void direct_field(uint32_t n, uint32_t modulus, uint32_t generator,
                             uint32_t step, uint32_t invstep, uint32_t trace,
                             uint8_t* phase, uint32_t* inverses) {
    auto table = [&](uint32_t c) {
        std::array<std::array<uint32_t, 256>, 4> t{};
        for (int k = 0; k < 4; k++) {
            for (int j = 1; j < 256; j *= 2) {
                for (int i = 0; i < j; i++) t[k][i + j] = t[k][i] ^ c;
                c <<= 1;
                if (c & (1U << n)) c ^= modulus;
            }
        }
        return t;
    };
    auto a = table(generator), b = table(step), c = table(invstep);
    auto advance = [](auto& t, uint32_t x) {
        return t[0][x & 255] ^ t[1][(x >> 8) & 255] ^ t[2][(x >> 16) & 255] ^
               t[3][(x >> 24) & 255];
    };
    uint32_t x = 1, v = 1, u = 1;
    uint64_t limit = uint64_t(1) << n;
    for (uint64_t i = 1; i < limit; i++) {
        phase[x] = 4 * __builtin_parity(trace & v);
        if (inverses) inverses[x] = u;
        x = advance(a, x);
        v = advance(b, v);
        u = advance(c, u);
    }
}

extern "C" void direct_sum(int n, const uint8_t* phase, const uint32_t* inverses,
                           uint32_t y, uint32_t invmask, int64_t* out) {
    uint64_t limit = uint64_t(1) << n;
    for (uint64_t x = inverses ? 1 : 0; x < limit; x++) {
        int flip = __builtin_parity(uint32_t(x) & y);
        if (inverses) flip ^= __builtin_parity(inverses[x] & invmask);
        int k = phase[x] ^ (flip * 4);
        out[k & 3] += (k < 4) ? 1 : -1;
    }
}

// Streaming zero-RAM direct Walsh evaluator for binary power phases Tr(a x^d) + <x, y>.
// Returns the exact signed Walsh integer W_n(a, y) = sum_{x in F_{2^n}} (-1)^{Tr(a x^d) + <x, y>}.
extern "C" int64_t direct_power_walsh(uint32_t n, uint64_t modulus, uint64_t generator,
                                      uint64_t step, uint64_t trace_mask, uint64_t y_mask) {
    auto make_table = [&](uint64_t c) {
        std::array<std::array<uint64_t, 256>, 8> t{};
        int nbytes = (n + 7) / 8;
        uint64_t top = uint64_t(1) << n;
        for (int k = 0; k < nbytes; k++) {
            for (int j = 1; j < 256; j *= 2) {
                for (int i = 0; i < j; i++) t[k][i + j] = t[k][i] ^ c;
                c <<= 1;
                if (c & top) c ^= modulus;
            }
        }
        return t;
    };
    auto ta = make_table(generator);
    auto tb = make_table(step);
    uint64_t limit = uint64_t(1) << n;
    uint64_t x = 1, v = 1;
    int64_t acc = 1;  // x = 0 contributes (-1)^0 = +1
    if (n <= 32) {
        for (uint64_t i = 1; i < limit; i++) {
            int bit = __builtin_parityll((trace_mask & v) ^ (y_mask & x));
            acc += bit ? -1 : 1;
            x = ta[0][x & 255] ^ ta[1][(x >> 8) & 255] ^ ta[2][(x >> 16) & 255] ^
                ta[3][(x >> 24) & 255];
            v = tb[0][v & 255] ^ tb[1][(v >> 8) & 255] ^ tb[2][(v >> 16) & 255] ^
                tb[3][(v >> 24) & 255];
        }
    } else {
        int nbytes = (n + 7) / 8;
        for (uint64_t i = 1; i < limit; i++) {
            int bit = __builtin_parityll((trace_mask & v) ^ (y_mask & x));
            acc += bit ? -1 : 1;
            uint64_t nx = 0, nv = 0;
            for (int k = 0; k < nbytes; k++) {
                nx ^= ta[k][(x >> (8 * k)) & 255];
                nv ^= tb[k][(v >> (8 * k)) & 255];
            }
            x = nx;
            v = nv;
        }
    }
    return acc;
}
