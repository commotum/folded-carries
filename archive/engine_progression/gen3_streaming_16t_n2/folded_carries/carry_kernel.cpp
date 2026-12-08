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

#include "carry_contract_wide.hpp"
#include "teichmuller_wide.hpp"
#include "binary_frobenius.hpp"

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

struct Vec2 {
    int x, y;
};

static inline int floor_div_pow2(int v, int sh) {
    if (sh <= 0) return v;
    if (sh >= 30) return v < 0 ? -1 : 0;
    int d = 1 << sh;
    return v >= 0 ? (v / d) : -((-v + d - 1) / d);
}

static inline int ceil_div_pow2(int v, int sh) {
    if (sh <= 0) return v;
    if (sh >= 30) return v > 0 ? 1 : 0;
    int d = 1 << sh;
    return v >= 0 ? ((v + d - 1) / d) : -((-v) / d);
}

static uint64_t key_xy(int x, int y) {
    return (uint64_t(uint32_t(x)) << 32) | uint32_t(y);
}

// Bidirectional b<=2 folded-carry planner:
// Stage 1 runs backward single-vector bucket Dijkstra from (tx, ty) to compute exact
// minimum remaining degree B[i][x, y] under signed layer-i forward box bounds (overflow-free
// for arbitrary h). Stage 2 extracts only guaranteed-live forward edges using B[i+1].
extern "C" void* plan_graph(int h, int b, int delta, int J, int nstart, const int* starts,
                            const int* offsets, const Support* entries, const int* boxes,
                            const int* vec_offsets, const Vec2* vecs) {
    (void)boxes;
    auto* result = new PlanResult;
    // Per-layer map (vx, vy) -> sorted vector of (k, power)
    std::vector<std::unordered_map<uint64_t, std::vector<std::pair<int, int>>>> layer_map(h);
    for (int i = 0; i < h; i++) {
        for (int j = offsets[i]; j < offsets[i + 1]; j++) {
            auto v = entries[j];
            layer_map[i][key_xy(v.x, v.y)].push_back({v.k, v.power});
        }
        for (auto& kv : layer_map[i]) {
            std::sort(kv.second.begin(), kv.second.end());
        }
    }

    // Per-layer single-vector extrema and prefix maxima for exact signed forward bounds:
    // 2*c^{(i)} = c^{(0)}/2^{i-1} + sum_{s<i} e^{(s)}/2^{i-1-s}.
    std::vector<int> vx_lo(h, 0), vx_hi(h, 0), vy_lo(h, 0), vy_hi(h, 0), vs_lo(h, 0), vs_hi(h, 0);
    for (int i = 0; i < h; i++) {
        for (int j = vec_offsets[i]; j < vec_offsets[i + 1]; j++) {
            Vec2 v = vecs[j];
            if (v.x < vx_lo[i]) vx_lo[i] = v.x;
            if (v.x > vx_hi[i]) vx_hi[i] = v.x;
            if (v.y < vy_lo[i]) vy_lo[i] = v.y;
            if (v.y > vy_hi[i]) vy_hi[i] = v.y;
            int s = v.x + v.y;
            if (s < vs_lo[i]) vs_lo[i] = s;
            if (s > vs_hi[i]) vs_hi[i] = s;
        }
    }
    std::vector<int> Mx_lo(h + 1, 0), Mx_hi(h + 1, 0), My_lo(h + 1, 0), My_hi(h + 1, 0),
        Ms_lo(h + 1, 0), Ms_hi(h + 1, 0);
    for (int i = 1; i <= h; i++) {
        Mx_lo[i] = std::min(Mx_lo[i - 1], vx_lo[i - 1]);
        Mx_hi[i] = std::max(Mx_hi[i - 1], vx_hi[i - 1]);
        My_lo[i] = std::min(My_lo[i - 1], vy_lo[i - 1]);
        My_hi[i] = std::max(My_hi[i - 1], vy_hi[i - 1]);
        Ms_lo[i] = std::min(Ms_lo[i - 1], vs_lo[i - 1]);
        Ms_hi[i] = std::max(Ms_hi[i - 1], vs_hi[i - 1]);
    }

    // Determine global grid bounds for flat L1/L2 cache array during backward Dijkstra.
    if (J < 1 || nstart <= 0) return result;
    int s_xlo = 0, s_xhi = 0, s_ylo = 0, s_yhi = 0;
    for (size_t s = 0; s < size_t(nstart); s++) {
        int x0 = starts[2 * s], y0 = starts[2 * s + 1];
        int tx = (b == 1) ? x0 * (1 << delta) : y0;
        int ty = (b == 1) ? 0 : x0 * (1 << delta);
        s_xlo = std::min({s_xlo, x0, tx});
        s_xhi = std::max({s_xhi, x0, tx});
        s_ylo = std::min({s_ylo, y0, ty});
        s_yhi = std::max({s_yhi, y0, ty});
    }
    int max_vx_lo = Mx_lo[h], max_vx_hi = Mx_hi[h];
    int max_vy_lo = My_lo[h], max_vy_hi = My_hi[h];
    int gx_lo = std::min(2 * s_xlo, s_xlo) + (2 * max_vx_lo - max_vx_hi) * J - 8;
    int gx_hi = std::max(2 * s_xhi, s_xhi) + (2 * max_vx_hi - max_vx_lo) * J + 8;
    int gy_lo = (b == 1) ? 0 : (std::min(2 * s_ylo, s_ylo) + (2 * max_vy_lo - max_vy_hi) * J - 8);
    int gy_hi = (b == 1) ? 0 : (std::max(2 * s_yhi, s_yhi) + (2 * max_vy_hi - max_vy_lo) * J + 8);
    int64_t gw = int64_t(gx_hi) - gx_lo + 1;
    int64_t gh = int64_t(gy_hi) - gy_lo + 1;
    bool use_flat = (gw > 0 && gh > 0 && gw * gh <= 4000000);

    const uint8_t INF = 255;
    std::vector<uint8_t> Bcur, Bnxt;
    if (use_flat) {
        Bcur.assign(size_t(gw * gh), INF);
        Bnxt.assign(size_t(gw * gh), INF);
    }
    auto flat_idx = [&](int x, int y) -> int {
        return int((int64_t(x - gx_lo)) * gh + (y - gy_lo));
    };

    std::vector<std::vector<int>> buckets(J + 1);
    std::vector<std::vector<std::pair<int, int>>> buckets_map(J + 1);
    std::vector<int> active, next_active;
    std::vector<std::vector<std::array<int, 3>>> B_layers(h + 1);

    for (size_t s = 0; s < size_t(nstart); s++) {
        int x0 = starts[2 * s], y0 = starts[2 * s + 1];
        int tx = (b == 1) ? x0 * (1 << delta) : y0;
        int ty = (b == 1) ? 0 : x0 * (1 << delta);

        // Quick global layer-h forward box check
        int fxh = floor_div_pow2(x0, h - 1), cxh = ceil_div_pow2(x0, h - 1);
        int fyh = floor_div_pow2(y0, h - 1), cyh = ceil_div_pow2(y0, h - 1);
        int fsh = floor_div_pow2(x0 + y0, h - 1), csh = ceil_div_pow2(x0 + y0, h - 1);
        if (2 * tx < fxh + Mx_lo[h] * J || 2 * tx > cxh + Mx_hi[h] * J) continue;
        if (b == 2) {
            if (2 * ty < fyh + My_lo[h] * J || 2 * ty > cyh + My_hi[h] * J) continue;
            if (2 * (tx + ty) < fsh + Ms_lo[h] * J || 2 * (tx + ty) > csh + Ms_hi[h] * J) continue;
        }

        // Stage 1: Backward single-vector bucket Dijkstra from (tx, ty) at layer h down to layer 0
        for (int i = 0; i <= h; i++) B_layers[i].clear();
        B_layers[h].push_back({tx, ty, 0});
        bool alive = true;

        if (use_flat) {
            int t_idx = flat_idx(tx, ty);
            Bcur[t_idx] = 0;
            active.clear();
            active.push_back(t_idx);
            for (int i = h - 1; i >= 0; i--) {
                int v_begin = vec_offsets[i], v_end = vec_offsets[i + 1];
                int r_xlo = std::min(Mx_lo[i], 2 * vx_lo[i]);
                int r_xhi = std::max(Mx_hi[i], 2 * vx_hi[i]);
                int r_ylo = std::min(My_lo[i], 2 * vy_lo[i]);
                int r_yhi = std::max(My_hi[i], 2 * vy_hi[i]);
                int r_slo = std::min(Ms_lo[i], 2 * vs_lo[i]);
                int r_shi = std::max(Ms_hi[i], 2 * vs_hi[i]);
                int fx = (i > 0) ? floor_div_pow2(x0, i - 1) : 2 * x0;
                int cx = (i > 0) ? ceil_div_pow2(x0, i - 1) : 2 * x0;
                int fy = (i > 0) ? floor_div_pow2(y0, i - 1) : 2 * y0;
                int cy = (i > 0) ? ceil_div_pow2(y0, i - 1) : 2 * y0;
                int fs = (i > 0) ? floor_div_pow2(x0 + y0, i - 1) : 2 * (x0 + y0);
                int cs = (i > 0) ? ceil_div_pow2(x0 + y0, i - 1) : 2 * (x0 + y0);

                for (int d = 0; d <= J; d++) buckets[d].clear();
                next_active.clear();
                for (int idx : active) {
                    int u = int(idx / gh) + gx_lo;
                    int w = int(idx % gh) + gy_lo;
                    uint8_t d = Bcur[idx];
                    Bcur[idx] = INF;
                    int gx = 2 * u, gy = 2 * w;
                    if (gx < gx_lo || gx > gx_hi || gy < gy_lo || gy > gy_hi) continue;
                    int rem = J - d;
                    if (i > 0) {
                        if (2 * gx < fx + r_xlo * rem || 2 * gx > cx + r_xhi * rem) continue;
                        if (b == 2) {
                            if (2 * gy < fy + r_ylo * rem || 2 * gy > cy + r_yhi * rem) continue;
                            if (2 * (gx + gy) < fs + r_slo * rem || 2 * (gx + gy) > cs + r_shi * rem)
                                continue;
                        }
                    } else {
                        if (gx < x0 + vx_lo[0] * rem || gx > x0 + vx_hi[0] * rem) continue;
                        if (b == 2) {
                            if (gy < y0 + vy_lo[0] * rem || gy > y0 + vy_hi[0] * rem) continue;
                            if (gx + gy < x0 + y0 + vs_lo[0] * rem ||
                                gx + gy > x0 + y0 + vs_hi[0] * rem)
                                continue;
                        }
                    }
                    int gidx = flat_idx(gx, gy);
                    if (d < Bnxt[gidx]) {
                        if (Bnxt[gidx] == INF) next_active.push_back(gidx);
                        Bnxt[gidx] = d;
                        buckets[d].push_back(gidx);
                    }
                }
                for (int d = 0; d < J; d++) {
                    auto& bkt = buckets[d];
                    for (size_t q = 0; q < bkt.size(); q++) {
                        int gidx = bkt[q];
                        if (Bnxt[gidx] != d) continue;
                        int gx = int(gidx / gh) + gx_lo;
                        int gy = int(gidx % gh) + gy_lo;
                        uint8_t nd = d + 1;
                        int rem = J - nd;
                        for (int vi = v_begin; vi < v_end; vi++) {
                            int nx = gx - vecs[vi].x;
                            int ny = gy - vecs[vi].y;
                            if (nx < gx_lo || nx > gx_hi || ny < gy_lo || ny > gy_hi) continue;
                            if (i > 0) {
                                if (2 * nx < fx + r_xlo * rem || 2 * nx > cx + r_xhi * rem)
                                    continue;
                                if (b == 2) {
                                    if (2 * ny < fy + r_ylo * rem || 2 * ny > cy + r_yhi * rem)
                                        continue;
                                    if (2 * (nx + ny) < fs + r_slo * rem ||
                                        2 * (nx + ny) > cs + r_shi * rem)
                                        continue;
                                }
                            } else {
                                if (nx < x0 + vx_lo[0] * rem || nx > x0 + vx_hi[0] * rem) continue;
                                if (b == 2) {
                                    if (ny < y0 + vy_lo[0] * rem || ny > y0 + vy_hi[0] * rem)
                                        continue;
                                    if (nx + ny < x0 + y0 + vs_lo[0] * rem ||
                                        nx + ny > x0 + y0 + vs_hi[0] * rem)
                                        continue;
                                }
                            }
                            int nidx = flat_idx(nx, ny);
                            if (nd < Bnxt[nidx]) {
                                if (Bnxt[nidx] == INF) next_active.push_back(nidx);
                                Bnxt[nidx] = nd;
                                buckets[nd].push_back(nidx);
                            }
                        }
                    }
                }
                active.clear();
                for (int gidx : next_active) {
                    uint8_t d = Bnxt[gidx];
                    Bnxt[gidx] = INF;
                    int px = int(gidx / gh) + gx_lo;
                    int py = int(gidx % gh) + gy_lo;
                    if (i == 0) {
                        if (px == x0 && py == y0) {
                            Bcur[gidx] = d;
                            active.push_back(gidx);
                            B_layers[0].push_back({px, py, d});
                        }
                        continue;
                    }
                    int rem = J - d;
                    if (2 * px < fx + Mx_lo[i] * rem || 2 * px > cx + Mx_hi[i] * rem) continue;
                    if (b == 2) {
                        if (2 * py < fy + My_lo[i] * rem || 2 * py > cy + My_hi[i] * rem) continue;
                        if (2 * (px + py) < fs + Ms_lo[i] * rem ||
                            2 * (px + py) > cs + Ms_hi[i] * rem)
                            continue;
                    }
                    Bcur[gidx] = d;
                    active.push_back(gidx);
                    B_layers[i].push_back({px, py, d});
                }
                if (active.empty()) {
                    alive = false;
                    break;
                }
            }
            for (int idx : active) Bcur[idx] = INF;
        } else {
            // Hash-map fallback for very large coordinate boxes
            std::unordered_map<uint64_t, uint8_t> Bcur_m, Bnxt_m;
            Bcur_m[key_xy(tx, ty)] = 0;
            for (int i = h - 1; i >= 0; i--) {
                int v_begin = vec_offsets[i], v_end = vec_offsets[i + 1];
                int r_xlo = std::min(Mx_lo[i], 2 * vx_lo[i]);
                int r_xhi = std::max(Mx_hi[i], 2 * vx_hi[i]);
                int r_ylo = std::min(My_lo[i], 2 * vy_lo[i]);
                int r_yhi = std::max(My_hi[i], 2 * vy_hi[i]);
                int r_slo = std::min(Ms_lo[i], 2 * vs_lo[i]);
                int r_shi = std::max(Ms_hi[i], 2 * vs_hi[i]);
                int fx = (i > 0) ? floor_div_pow2(x0, i - 1) : 2 * x0;
                int cx = (i > 0) ? ceil_div_pow2(x0, i - 1) : 2 * x0;
                int fy = (i > 0) ? floor_div_pow2(y0, i - 1) : 2 * y0;
                int cy = (i > 0) ? ceil_div_pow2(y0, i - 1) : 2 * y0;
                int fs = (i > 0) ? floor_div_pow2(x0 + y0, i - 1) : 2 * (x0 + y0);
                int cs = (i > 0) ? ceil_div_pow2(x0 + y0, i - 1) : 2 * (x0 + y0);
                for (int d = 0; d <= J; d++) buckets_map[d].clear();
                Bnxt_m.clear();
                for (auto& kv : Bcur_m) {
                    int u = int(int32_t(kv.first >> 32)), w = int(int32_t(kv.first & 0xffffffff));
                    uint8_t d = kv.second;
                    int gx = 2 * u, gy = 2 * w;
                    uint64_t gk = key_xy(gx, gy);
                    auto it = Bnxt_m.find(gk);
                    if (it == Bnxt_m.end() || d < it->second) {
                        Bnxt_m[gk] = d;
                        buckets_map[d].push_back({gx, gy});
                    }
                }
                for (int d = 0; d < J; d++) {
                    auto& bkt = buckets_map[d];
                    for (size_t q = 0; q < bkt.size(); q++) {
                        int gx = bkt[q].first, gy = bkt[q].second;
                        if (Bnxt_m[key_xy(gx, gy)] != d) continue;
                        uint8_t nd = d + 1;
                        int rem = J - nd;
                        for (int vi = v_begin; vi < v_end; vi++) {
                            int nx = gx - vecs[vi].x, ny = gy - vecs[vi].y;
                            if (i > 0) {
                                if (2 * nx < fx + r_xlo * rem || 2 * nx > cx + r_xhi * rem)
                                    continue;
                                if (b == 2) {
                                    if (2 * ny < fy + r_ylo * rem || 2 * ny > cy + r_yhi * rem)
                                        continue;
                                    if (2 * (nx + ny) < fs + r_slo * rem ||
                                        2 * (nx + ny) > cs + r_shi * rem)
                                        continue;
                                }
                            } else {
                                if (nx < x0 + vx_lo[0] * rem || nx > x0 + vx_hi[0] * rem) continue;
                                if (b == 2 && (ny < y0 + vy_lo[0] * rem || ny > y0 + vy_hi[0] * rem))
                                    continue;
                            }
                            uint64_t nk = key_xy(nx, ny);
                            auto it = Bnxt_m.find(nk);
                            if (it == Bnxt_m.end() || nd < it->second) {
                                Bnxt_m[nk] = nd;
                                buckets_map[nd].push_back({nx, ny});
                            }
                        }
                    }
                }
                Bcur_m.clear();
                for (auto& kv : Bnxt_m) {
                    int px = int(int32_t(kv.first >> 32)), py = int(int32_t(kv.first & 0xffffffff));
                    uint8_t d = kv.second;
                    if (i == 0) {
                        if (px == x0 && py == y0) {
                            Bcur_m[kv.first] = d;
                            B_layers[0].push_back({px, py, d});
                        }
                        continue;
                    }
                    int rem = J - d;
                    if (2 * px < fx + Mx_lo[i] * rem || 2 * px > cx + Mx_hi[i] * rem) continue;
                    if (b == 2) {
                        if (2 * py < fy + My_lo[i] * rem || 2 * py > cy + My_hi[i] * rem) continue;
                        if (2 * (px + py) < fs + Ms_lo[i] * rem ||
                            2 * (px + py) > cs + Ms_hi[i] * rem)
                            continue;
                    }
                    Bcur_m[kv.first] = d;
                    B_layers[i].push_back({px, py, d});
                }
                if (Bcur_m.empty()) {
                    alive = false;
                    break;
                }
            }
        }
        if (!alive) continue;

        // Stage 2: Extract guaranteed-live forward edges using B_layers[i+1]
        std::vector<std::array<int, 3>> states{{x0, y0, 0}}, next;
        std::vector<std::vector<Arc>> history(h);
        for (int i = 0; i < h && !states.empty(); i++) {
            result->reached += states.size();
            std::unordered_map<uint64_t, int> ids;
            const auto& lmap = layer_map[i];
            const auto& bnext = B_layers[i + 1];
            next.clear();
            for (int src = 0; src < (int)states.size(); src++) {
                auto [x, y, used] = states[src];
                for (const auto& tgt : bnext) {
                    int u = tgt[0], w = tgt[1], bdist = tgt[2];
                    int max_k = J - used - bdist;
                    if (max_k < 0) continue;
                    auto it = lmap.find(key_xy(2 * u - x, 2 * w - y));
                    if (it == lmap.end()) continue;
                    for (auto [k, power] : it->second) {
                        if (k > max_k) break;
                        if (i + 1 == h) {
                            history[i].push_back({src, used + k, power, k, used});
                        } else {
                            auto [dit, inserted] =
                                ids.emplace(key(u, w, used + k), (int)next.size());
                            if (inserted) next.push_back({u, w, used + k});
                            history[i].push_back({src, dit->second, power, k, used});
                        }
                    }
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
        result->starts.push_back(int(s));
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

#include "gf2_invert.hpp"
#include "welch_automaton.hpp"

// Return the precision needed for the conjugate orbits, including the bits
// consumed by exact division of the selected local powers. An unchanged L
// is also the ordinary fused path for a graph without useful divisibility.
extern "C" int carry_slot_precision_view(
        int n, int J, int L, int layers, const int* desc, const Edge* edges,
        int edge_view, int factor_W, const std::uint64_t* factors, int h, const int* index_offsets,
        const int* recipe_indices, const int* local_v2) noexcept {
    using namespace fc_contract;
    try {
        if (n <= 0 || J < 0 || L <= 0 || layers < 0 || (layers && !desc) || factor_W < 1 ||
            h < 0 || !index_offsets || index_offsets[0]) return -1;
        const Size moments = Size(J)+1;
        const Graph graph(layers,desc,moments,std::vector<U>().max_size()/Size(n),edges && factors,edge_view);
        if (!layers) return L;
        if (!graph.uniform || graph.path_length != Size(h)) return 0;
        for (int i = 0; i < h; ++i) {
            if (index_offsets[i+1] < index_offsets[i] ||
                graph.slices[i].offset != Size(index_offsets[i]) ||
                graph.slices[i].num != Size(index_offsets[i+1]-index_offsets[i])) return -1;
        }
        if (!index_offsets[h]) return L;
        if (!local_v2 || !recipe_indices) return -1;
        const int* end = local_v2+index_offsets[h];
        const auto range = std::minmax_element(local_v2,end);
        if (*range.first < 0 || *range.second >= L) return L;
        const int p = narrow_bits(graph,edges,Size(factor_W),factors,L,local_v2,recipe_indices);
        if (p < 1 || p > 64 || *range.second >= L-p) return L;
        return p+*range.second;
    } catch (...) { return -1; }
}

extern "C" int carry_slot_precision(
        int n, int J, int L, int layers, const int* desc, const Edge* edges,
        int factor_W, const std::uint64_t* factors, int h, const int* index_offsets,
        const int* recipe_indices, const int* local_v2) noexcept {
    return carry_slot_precision_view(n,J,L,layers,desc,edges,0,factor_W,factors,h,index_offsets,
                                     recipe_indices,local_v2);
}

// Each pointer addresses an n-row orbit, a single repeated row when marked,
// or an identically zero orbit (nullptr). All buffers are borrowed for this
// call. The callback returns only the current slot's selected DAG outputs.
extern "C" int carry_eval_and_run_threaded(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int edge_view, int factor_W, const std::uint64_t* factors,
        int h, int num_stencils, const std::uint64_t* const* conj_ptrs,
        const int* repeated_rows, const std::uint64_t* multipliers, int multiplier_words,
        const int* vec_counts, const int* term_offsets, const int* term_stencil,
        const int* term_conj, const int* recipe_offsets, const int* needed_ids,
        const int* recipe_sizes, const int* parent_offsets, const int* parent_prev,
        const int* parent_vec, const int* index_offsets, const int* indices_flat,
        int eval_L, const int* local_v2, std::uint64_t* out, int scalar, int threads, int compact, int slot_limit, double* elapsed) noexcept {
    using namespace fc_contract;
    try {
        if (threads < 1 || slot_limit < 0 || (slot_limit && (!compact || !elapsed)) || (compact && eval_L == L) || n <= 0 || J < 0 || L <= 0 || eval_L <= 0 || eval_L > L || lower_count < 0 ||
            (lower_count && !lower) || layers < 0 || (layers && !desc) || factor_W < 1 ||
            h < 0 || num_stencils < 0 || !out || !index_offsets || index_offsets[0]) return -1;
        const Size moments = Size(J)+1, W = (Size(L)+63)/64;
        const Size stride = fc_ring::detail::checked_product(Size(n),W);
        const Size max_rows = std::vector<U>().max_size()/stride;
        if (moments > max_rows) return -1;
        const Graph graph(layers,desc,moments,max_rows,edges && factors,edge_view);
        if (!layers) {
            std::fill_n(out,moments*(compact ? 3 : stride),U(0));
            return 0;
        }
        if (!graph.uniform || graph.path_length != Size(h)) return -1;
        for (int i = 0; i < h; ++i) {
            if (index_offsets[i+1] < index_offsets[i] ||
                graph.slices[i].offset != Size(index_offsets[i]) ||
                graph.slices[i].num != Size(index_offsets[i+1]-index_offsets[i])) return -1;
        }
        const RingRL eval_ring(n,eval_L,lower,lower_count,eval_L == L);
        fc_powers::SlotEvaluator eval(eval_ring,num_stencils,conj_ptrs,repeated_rows,
            multipliers,multiplier_words,{vec_counts,term_offsets,term_stencil,term_conj,
            recipe_offsets,needed_ids,recipe_sizes,parent_offsets,parent_prev,parent_vec,
            index_offsets,indices_flat});
        if (eval_L < L) {
            if (!local_v2 || !indices_flat || !index_offsets[h]) return -1;
            const auto bounds = std::minmax_element(local_v2,local_v2+index_offsets[h]);
            if (*bounds.first < 0 || *bounds.second >= eval_L) return -1;
            run_narrow_slots(Size(n),L,moments,graph,edges,Size(factor_W),factors,lower,
                lower_count,local_v2,indices_flat,out,eval_L-*bounds.second,[&](Size i, SlotWorkers& pool, int bits){
                    return eval.normalized_slot(i,local_v2,pool,bits,lower,lower_count);
                },threads,compact,slot_limit,elapsed);
        } else {
            auto get_slot = [&](Size i){ return eval.slot(i); };
            if (scalar) {
                const RingRL scalar_ring(1,L,nullptr,0,true);
                run_slots(scalar_ring,stride,moments,graph,edges,Size(factor_W),factors,out,nullptr,0,get_slot,threads);
            } else {
                run_slots(eval_ring,stride,moments,graph,edges,Size(factor_W),factors,out,lower,lower_count,get_slot,threads);
            }
        }
        return 0;
    } catch (...) { return -1; }
}

extern "C" int fc_field_frobenius(int n, const int* lower, int count, std::uint64_t* value,
                                  int times) noexcept {
    if (n <= 0 || count <= 0 || times < 0) return -1;
    try { return fc_field::frobenius(n,lower,count,value,times); }
    catch (...) { return -1; }
}

extern "C" int carry_eval_and_run_wide(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int factor_W, const std::uint64_t* factors,
        int h, int num_stencils, const std::uint64_t* const* conj_ptrs,
        const int* repeated_rows, const std::uint64_t* multipliers, int multiplier_words,
        const int* vec_counts, const int* term_offsets, const int* term_stencil,
        const int* term_conj, const int* recipe_offsets, const int* needed_ids,
        const int* recipe_sizes, const int* parent_offsets, const int* parent_prev,
        const int* parent_vec, const int* index_offsets, const int* indices_flat,
        int eval_L, const int* local_v2, std::uint64_t* out, int scalar) noexcept {
    return carry_eval_and_run_threaded(n,J,L,lower_count,lower,layers,desc,edges,0,factor_W,factors,
        h,num_stencils,conj_ptrs,repeated_rows,multipliers,multiplier_words,vec_counts,term_offsets,
        term_stencil,term_conj,recipe_offsets,needed_ids,recipe_sizes,parent_offsets,parent_prev,
        parent_vec,index_offsets,indices_flat,eval_L,local_v2,out,scalar,1,0,0,nullptr);
}

extern "C" int fc_field_product(std::uint64_t* out, const std::uint64_t* a,
                                const std::uint64_t* b, std::size_t words) noexcept {
    try { return fc_contract::NarrowProduct::packed_binary_product(out,a,b,words); }
    catch (...) { return -1; }
}
