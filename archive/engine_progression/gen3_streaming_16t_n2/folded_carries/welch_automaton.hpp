// Constant-slack Welch carry automaton. See welch_automaton_spec.md for the
// carry coordinates, degree caps, seam twist and native packing convention.
#ifndef FOLDED_CARRIES_WELCH_AUTOMATON_HPP
#define FOLDED_CARRIES_WELCH_AUTOMATON_HPP

#include <algorithm>
#include <array>
#include <bitset>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <map>
#include "welch_edges.hpp"
#include <limits>
#include <memory>
#include <stdexcept>
#include <utility>
#include <unordered_map>
#include <vector>

namespace welch {

using std::uint16_t;
using std::uint32_t;
using std::uint64_t;
using Wide = unsigned __int128;
using Words = std::array<uint64_t, 3>;

// A uint32_t upper argument and k <= 6 need at most 192 bits, including
// the intermediate product before division. Return least-significant limb first.
inline Words binomial(uint32_t j, unsigned k) {
    if (k > 6) throw std::invalid_argument("Welch binomial degree exceeds six");
    if (k > j) return {};
    k = std::min(k, j - k);
    Words value{1, 0, 0};
    for (unsigned d = 1; d <= k; ++d) {
        uint64_t carry = 0;
        for (auto& word : value) {
            Wide product = Wide(word) * (j - k + d) + carry;
            word = uint64_t(product);
            carry = uint64_t(product >> 64);
        }
        uint64_t remainder = 0;
        for (std::size_t i = value.size(); i-- != 0;) {
            Wide dividend = (Wide(remainder) << 64) | value[i];
            value[i] = uint64_t(dividend / d);
            remainder = uint64_t(dividend % d);
        }
    }
    return value;
}

struct Factor {
    uint64_t lo, hi;
    uint32_t j, k;
};

static_assert(sizeof(Edge) == 16 && sizeof(int) == 4, "NativeGraph needs 32-bit fields");
static_assert(sizeof(std::array<int, 6>) == 24, "NativeGraph needs six contiguous descriptor fields");

struct Plan {
    int h, recipe0_size, recipe_bulk_size;
    uint64_t states = 0;
    std::vector<std::array<int, 6>> desc;
    EdgeTable transitions;
    std::vector<std::size_t> edge_offsets{0};
    std::vector<Factor> factors;
    std::vector<int> offsets, indices;
};

// Merge the at most five strictly increasing columns C(k+1,k)..C(J,k).
// Direct (j,k) lookup then identifies equal factors, including accidental
// coincidences across columns, in worst-case O(1) per edge. Assign the final
// IDs lazily so their order is first use in the graph, not numeric order.
class FactorIndex {
    struct Group {
        Words value;
        std::size_t id = std::numeric_limits<std::size_t>::max();
    };
    std::vector<std::array<std::size_t, 6>> groups;
    std::vector<Group> values;
public:
    FactorIndex(int J, int cap) : groups(std::size_t(J) + 1) {
        values.push_back({{1, 0, 0}});
        std::array<int, 6> row{};
        std::array<Words, 6> head{};
        for (int k = 1; k <= cap; ++k) {
            row[k] = k + 1;
            head[k] = binomial(row[k], k);
        }
        for (;;) {
            int least = 0;
            for (int k = 1; k <= cap; ++k) {
                if (row[k] > J) continue;
                if (!least || std::lexicographical_compare(head[k].rbegin(), head[k].rend(),
                                                           head[least].rbegin(), head[least].rend()))
                    least = k;
            }
            if (!least) break;
            const Words value = head[least];
            values.push_back({value});
            for (int k = 1; k <= cap; ++k) {
                if (row[k] <= J && head[k] == value) {
                    groups[row[k]][k] = values.size() - 1;
                    if (++row[k] <= J) head[k] = binomial(row[k], k);
                }
            }
        }
    }

    uint32_t intern(Plan& plan, int j, int k) {
        auto& group = values[groups[j][k]];
        if (group.id == std::numeric_limits<std::size_t>::max()) {
            group.id = plan.factors.size();
            if (group.id > std::numeric_limits<uint32_t>::max())
                throw std::length_error("factor ID exceeds NativeGraph edge width");
            plan.factors.push_back({group.value[0], group.value[1], uint32_t(j), uint32_t(k)});
        }
        return uint32_t(group.id);
    }
};

using Point = std::pair<int, int>;
struct DigitSum {
    int x, y, k, id;
};

struct Recipes {
    int size = 1;
    std::array<std::vector<DigitSum>, 4> bins;
    std::vector<int> offsets{0}, pairs;

    Recipes(int digits, int cap) {
        constexpr std::array<Point, 6> alphabet{{{6,2}, {2,0}, {1,6}, {0,2}, {3,1}, {1,0}}};
        // At most six digits of vector components <= 6. The dense lookup is
        // degree-local; the separate vector preserves first-encounter order.
        constexpr int side = 37;
        std::vector<DigitSum> level{{0, 0, 0, 0}};
        bins[0] = level;
        std::vector<std::vector<Point>> parents(1);
        for (int k = 1; k <= cap; ++k) {
            std::array<int, side * side> ids;
            ids.fill(-1);
            std::vector<DigitSum> next;
            for (auto p : level) {
                for (int digit = 0; digit < digits; ++digit) {
                    int x = p.x + alphabet[digit].first;
                    int y = p.y + alphabet[digit].second;
                    int& id = ids[side * x + y];
                    if (id < 0) {
                        id = size++;
                        next.push_back({x, y, k, id});
                        bins[2 * (x % 2) + y % 2].push_back(next.back());
                        parents.emplace_back();
                    }
                    parents[id].emplace_back(p.id, digit);
                }
            }
            next.swap(level);
        }
        for (const auto& row : parents) {
            for (auto [parent, digit] : row) {
                pairs.push_back(parent);
                pairs.push_back(digit);
            }
            offsets.push_back(int(pairs.size() / 2));
        }
    }
};

using Mask = std::bitset<576>;
struct Arc {
    uint16_t dst, recipe;
    int k;
};

class Machine {
    int bound, qmin, nq;
public:
    int bulk_cap;
    Recipes seam, bulk;
    std::vector<std::vector<Arc>> outgoing;
    std::vector<Mask> predecessors;
    std::vector<Point> candidates;

    int state(int x, int y, int q) const {
        return ((x - 1) * (bound / 2) + y / 2 - 1) * nq + q - qmin;
    }
    int excess(int state_id) const { return state_id % nq + qmin; }

    std::vector<Arc> arcs(int x, int y, int q, const Recipes& recipes) const {
        std::vector<Arc> result;
        for (auto r : recipes.bins[2 * (x % 2) + y % 2]) {
            int X = (x + r.x) / 2, Y = (y + r.y) / 2, Q = q + r.k - 1;
            if (X < 1 || X > bound || Y < 2 || Y > bound || Y % 2 ||
                Q < qmin || Q >= qmin + nq) continue;
            result.push_back({uint16_t(state(X, Y, Q)), uint16_t(r.id), r.k});
        }
        return result;
    }

    Machine(int s, int seam_degree, int bulk_degree)
        : bound(6 * (1 + s)), qmin(-1 - s), nq(5 + 3 * s), bulk_cap(bulk_degree),
          seam(6, seam_degree), bulk(4, bulk_degree),
          outgoing(bound * (bound / 2) * nq), predecessors(outgoing.size()) {
        for (int x = 1; x <= bound; ++x) {
            for (int y = 2; y <= bound; y += 2) {
                for (int q = qmin; q < qmin + nq; ++q) {
                    int src = state(x, y, q);
                    outgoing[src] = arcs(x, y, q, bulk);
                    for (auto arc : outgoing[src]) predecessors[arc.dst].set(src);
                }
            }
        }
        if (!s) {
            for (int x = 1; x <= 3; ++x)
                for (int y = 1; y <= 6; ++y) candidates.emplace_back(x, y);
        } else {
            const std::array<std::vector<int>, 6> ys{{
                {1,2,3,4,5,6,7}, {1,2,3,4,5,6,8,10,11,12}, {1,2,3,4,5,6,7,8,9,11},
                {2,4,6,7,8,10,12}, {2,4,6}, {2,4,6}
            }};
            for (int x = 1; x <= 6; ++x)
                for (int y : ys[x - 1]) candidates.emplace_back(x, y);
        }
    }
};

template<int SeamCap, int BulkCap>
inline const Machine& machine(int s) {
    if (s) {
        static const Machine signed_machine(1, SeamCap + 2, BulkCap + 2);
        return signed_machine;
    }
    static const Machine support_machine(0, SeamCap, BulkCap);
    return support_machine;
}

inline const Machine& tables(int h, int s) {
    if (h == 2) return machine<2, 2>(s);
    if (h == 3 || h == 5) return machine<3, 2>(s);
    if (h >= 6 && h % 2 == 0) return machine<4, 3>(s);
    return machine<3, 3>(s);
}

inline const Recipes* recipe_table(int h, int s, int bulk) noexcept {
    if (h < 2 || (s != 0 && s != 1) || (bulk != 0 && bulk != 1)) return nullptr;
    try {
        const auto& m = tables(h, s);
        return bulk ? &m.bulk : &m.seam;
    } catch (...) {
        return nullptr;
    }
}

class Suffix {
    std::vector<Mask> masks;
public:
    Suffix(const Machine& m, int h, int s, Point start) {
        Mask target;
        for (int q = 1; q <= 1 + s; ++q) target.set(m.state(start.second, 2 * start.first, q));
        masks.push_back(target);
        for (int length = 1; length < h; ++length) {
            Mask pred;
            for (std::size_t dst = 0; dst < m.predecessors.size(); ++dst)
                if (masks.back()[dst]) pred |= m.predecessors[dst];
            // The exact preimage is a function. Equality proves repetition;
            // retain one copy of each mask in the repeating pair.
            if (length >= 2 && pred == masks[length - 2]) break;
            masks.push_back(pred);
        }
    }

    const Mask& operator[](std::size_t length) const {
        if (length < masks.size()) return masks[length];
        return masks[masks.size() - 2 + (length - masks.size()) % 2];
    }
};

struct Layer {
    const Mask* suffix = nullptr;
    uint32_t shape = 0;
    std::vector<uint16_t> sources, destinations;
    std::vector<LayerArc> edges;

    void build(const Machine& m, const Mask& allowed, const std::vector<uint16_t>& from,
               const std::vector<Arc>* seam = nullptr) {
        if (suffix == &allowed && sources == from) return;
        shape = 0;
        suffix = &allowed;
        sources = from;
        destinations.clear();
        edges.clear();
        std::array<int, 576> ids;
        ids.fill(-1);
        for (std::size_t src = 0; src < from.size(); ++src) {
            for (auto arc : seam ? *seam : m.outgoing[from[src]]) {
                if (!allowed[arc.dst]) continue;
                int& id = ids[arc.dst];
                if (id < 0) {
                    id = int(destinations.size());
                    destinations.push_back(arc.dst);
                }
                edges.push_back({uint16_t(src), uint16_t(id), arc.recipe, m.excess(arc.dst), arc.k});
            }
        }
    }
};

inline Plan build(int h, int s) {
    if (h < 2 || (s != 0 && s != 1)) throw std::invalid_argument("invalid Welch parameters");
    if (h > std::numeric_limits<int>::max() - 2 - s)
        throw std::length_error("moment count exceeds NativeGraph descriptor width");
    int J = h + 1 + s;
    const auto& m = tables(h, s);
    Plan plan{};
    plan.h = h;
    plan.recipe0_size = m.seam.size;
    plan.recipe_bulk_size = m.bulk.size;
    FactorIndex factors(J, m.bulk_cap);
    factors.intern(plan,0,0);
    auto& table=plan.transitions;
    table.h=h;
    table.shapes.emplace_back();
    table.factor_ids.resize(std::size_t(J)+1);
    std::unordered_map<uint64_t,std::vector<uint32_t>> shape_buckets;
    auto intern_shape = [&](const std::vector<LayerArc>& row) {
        uint64_t hash = 0;
        for (const auto& e : row) {
            const uint64_t fields = uint64_t(e.src) | uint64_t(e.dst)<<10 |
                    uint64_t(e.recipe)<<20 | uint64_t(e.q+2)<<36 | uint64_t(e.k)<<40;
            hash = (hash^fields)*UINT64_C(1099511628211);
        }
        auto& bucket = shape_buckets[hash];
        for (uint32_t id : bucket)
            if (row == table.shapes[id]) return id;
        const uint32_t id = uint32_t(table.shapes.size());
        bucket.push_back(id);
        table.shapes.push_back(row);
        return id;
    };

    // -1 = unused, >= 0 = present; fill in the actual ranks after emission.
    std::vector<std::int16_t> ranks(m.seam.size + std::size_t(h - 1) * m.bulk.size, -1);
    auto slot_ranks = [&](int i) {
        return ranks.data() + (i == 0 ? 0 : m.seam.size + std::size_t(i - 1) * m.bulk.size);
    };
    for (int i = 0; i < h; ++i) {
        bool last = i == h - 1;
        plan.desc.push_back({i == 0, last, last ? J + 1 : 1, 1, 0, 0});
        table.shape_by_layer.push_back(0);
        plan.edge_offsets.push_back(plan.edge_offsets.back()+1);
        slot_ranks(i)[0] = 0;
    }
    plan.states = h;

    for (Point start : m.candidates) {
        Suffix suffix(m, h, s, start);
        auto seam = m.arcs(start.first, start.second, 0, m.seam);
        Layer first, bulk[2];
        first.build(m, suffix[h - 1], {0}, &seam);
        if (first.edges.empty()) continue;
        Layer* layer = &first;
        for (int i = 0; i < h; ++i) {
            if (i > 0) {
                auto& next = bulk[i % 2];
                next.build(m, suffix[h - 1 - i], layer->destinations);
                layer = &next;
            }
            bool last = i == h - 1;
            int size = last ? J + 1 : int(layer->destinations.size());
            plan.desc.push_back({i == 0, last, size, int(layer->edges.size()), 0, 0});
            plan.states += layer->sources.size();
            if (!layer->shape) layer->shape = intern_shape(layer->edges);
            table.shape_by_layer.push_back(layer->shape);
            plan.edge_offsets.push_back(plan.edge_offsets.back()+layer->edges.size());
            auto* used = slot_ranks(i);
            for (auto e : layer->edges) {
                // A live prefix has degree <= J, including final moment edges.
                int degree = int(std::int64_t(i) + 1 + e.q);
                if (i != 0)
                    table.factor_ids[degree][e.k] = factors.intern(plan,degree,e.k);
                used[e.recipe] = 0;
            }
        }
    }

    std::map<std::vector<std::int16_t>,uint32_t> rank_ids;
    plan.offsets.push_back(0);
    for (int i = 0; i < h; ++i) {
        auto* rank = slot_ranks(i);
        int nrecipes = i == 0 ? m.seam.size : m.bulk.size;
        int nused = 0;
        for (int id = 0; id < nrecipes; ++id) {
            if (rank[id] < 0) continue;
            rank[id] = std::int16_t(nused++);
            plan.indices.push_back(id);
        }
        if (plan.indices.size() > std::size_t(std::numeric_limits<int>::max()))
            throw std::length_error("power offset exceeds NativeGraph descriptor width");
        plan.offsets.push_back(int(plan.indices.size()));
        auto [it,fresh] = rank_ids.emplace(std::vector<std::int16_t>(rank,rank+nrecipes),
                                           uint32_t(table.ranks.size()));
        if (fresh) table.ranks.push_back(it->first);
        table.rank_by_slot.push_back(it->second);
    }
    int i = 0;
    for (auto& desc : plan.desc) {
        desc[4] = plan.offsets[i];
        desc[5] = plan.offsets[i + 1] - desc[4];
        if (++i == h) i = 0;
    }
    return plan;
}

} // namespace welch

// Inline definitions are safe across translation units. Keep the exported
// entry points in the shared object even when only called through ctypes.
#define WELCH_C_API extern "C" [[gnu::used]] inline

// bulk = 0 selects the seam, bulk = 1 the shared interior alphabet.
// Counts are [recipe count including zero, total (parent, digit) pairs].
// Invalid inputs/allocation failure yield zero counts and an empty export.
WELCH_C_API void welch_recipe_counts(int h, int s, int bulk, std::uint64_t* out) {
    const auto* r = welch::recipe_table(h, s, bulk);
    out[0] = r ? r->size : 0;
    out[1] = r ? r->pairs.size() / 2 : 0;
}

// offsets[recipe_count + 1] indexes pairs, each stored as two int32 fields.
// Recipe zero is empty. All other parent/digit lists are in discovery order.
WELCH_C_API void welch_recipe_export(int h, int s, int bulk, int* offsets, int* pairs) {
    if (const auto* r = welch::recipe_table(h, s, bulk)) {
        std::copy(r->offsets.begin(), r->offsets.end(), offsets);
        std::copy(r->pairs.begin(), r->pairs.end(), pairs);
    }
}

WELCH_C_API void* welch_plan_graph(int h, int s) noexcept {
    try {
        return new welch::Plan(welch::build(h, s));
    } catch (...) {
        return nullptr;
    }
}

// [0] starts, [1] live edges, [2] live source states, [3] factor count,
// [4] sum of slot index counts, [5] seam recipe count, [6] bulk recipe count.
WELCH_C_API void welch_plan_counts(void* opaque, std::uint64_t* out) {
    const auto& p = *static_cast<welch::Plan*>(opaque);
    out[0] = p.desc.size() / p.h;
    out[1] = p.edge_offsets.back();
    out[2] = p.states;
    out[3] = p.factors.size();
    out[4] = p.indices.size();
    out[5] = p.recipe0_size;
    out[6] = p.recipe_bulk_size;
}

// Exact representatives in dictionary order, including any factors > 128 bits.
// Call before pack_and_free; the contraction ABI separately stores low/high limbs.
WELCH_C_API void welch_plan_factor_pairs(void* opaque, std::uint32_t* pairs) {
    const auto& p = *static_cast<welch::Plan*>(opaque);
    for (auto f : p.factors) {
        *pairs++ = f.j;
        *pairs++ = f.k;
    }
}

WELCH_C_API void welch_plan_free(void* opaque) {
    delete static_cast<welch::Plan*>(opaque);
}

// stride == 0 requests tightly concatenated index lists; otherwise each slot
// begins at i * stride. An invalid h or insufficient/negative stride consumes
// the plan without writing to any output buffers.
WELCH_C_API void welch_plan_pack_and_free(void* opaque, int h, int* desc, Edge* edges,
                                         std::uint64_t* factors, int* counts, int* indices,
                                         int stride) {
    std::unique_ptr<welch::Plan> p(static_cast<welch::Plan*>(opaque));
    if (!p || h != p->h || stride < 0) return;
    if (stride > 0) {
        for (int i = 0; i < h; ++i)
            if (p->offsets[i + 1] - p->offsets[i] > stride) return;
    }
    std::memcpy(desc, p->desc.data(), p->desc.size() * sizeof(p->desc[0]));
    for (std::size_t q=0; q<p->desc.size(); ++q)
        for (int j=0; j<p->desc[q][3]; ++j)
            *edges++ = p->transitions.at(q,std::size_t(j));
    for (auto f : p->factors) {
        *factors++ = f.lo;
        *factors++ = f.hi;
    }
    for (int i = 0; i < h; ++i) {
        counts[i] = p->offsets[i + 1] - p->offsets[i];
        auto offset = stride ? std::size_t(i) * stride : std::size_t(p->offsets[i]);
        std::copy_n(p->indices.data() + p->offsets[i], counts[i], indices + offset);
    }
}


// Borrow compact transitions and canonical descriptors until welch_plan_free.
// The compatibility exporter above continues to flatten ordinary Edge records.
WELCH_C_API const void* welch_plan_view(void* opaque, int* desc, std::uint64_t* factors,
                                        int* offsets, int* indices) {
    const auto& p = *static_cast<welch::Plan*>(opaque);
    std::memcpy(desc,p.desc.data(),p.desc.size()*sizeof(p.desc[0]));
    for (auto f : p.factors) { *factors++=f.lo; *factors++=f.hi; }
    std::copy(p.offsets.begin(),p.offsets.end(),offsets);
    std::copy(p.indices.begin(),p.indices.end(),indices);
    return &p.transitions;
}

// The descriptors remain ordinary mutable arrays in Python. A count edit
// may move a layer boundary in the flat ABI; that case uses the flat buffer.
WELCH_C_API int welch_plan_check_layout(void* opaque, std::size_t layers, const int* desc,
                                        std::size_t available) noexcept {
    const auto& p = *static_cast<welch::Plan*>(opaque);
    bool same = layers == p.desc.size();
    for (std::size_t q = 0; q < layers; ++q) {
        const int count = desc[6*q+3];
        if (count < 0 || std::size_t(count) > available) return -1;
        available -= std::size_t(count);
        if (same && count != p.desc[q][3]) same = false;
    }
    return same ? 1 : 0;
}

// Used for Python inspection of the logical edge array, including random
// slices. Bulk reads walk layer boundaries once, in the planner's edge order.
WELCH_C_API void welch_plan_read_edges(void* opaque, std::size_t begin,
                                       std::size_t count, Edge* out) {
    const auto& p = *static_cast<welch::Plan*>(opaque);
    if (!count || begin>p.edge_offsets.back() || count>p.edge_offsets.back()-begin) return;
    std::size_t q=std::size_t(std::upper_bound(p.edge_offsets.begin(),p.edge_offsets.end(),begin)
                              -p.edge_offsets.begin()-1);
    for (std::size_t i=0; i<count; ++i,++begin) {
        while (p.edge_offsets[q+1]==begin) ++q;
        out[i]=p.transitions.at(q,begin-p.edge_offsets[q]);
    }
}

#undef WELCH_C_API
#endif
