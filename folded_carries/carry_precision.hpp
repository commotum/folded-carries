#ifndef FOLDED_CARRIES_CARRY_PRECISION_HPP
#define FOLDED_CARRIES_CARRY_PRECISION_HPP

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace fc_contract {

// Every state is represented as 2^v times an integral ring element. For an
// incoming edge the guaranteed valuation is source_v + factor_v + power_v.
// Taking the minimum across incoming edges leaves an integral nonnegative
// shift for every contribution. Thus all normalized intermediate arithmetic
// may be done modulo 2^P: if v+P >= L at every terminal state, multiplying
// by 2^v there recovers the required output modulo 2^L.
class PrecisionPlan {
    using Size = std::size_t;
    using Word = std::uint64_t;
    const int L;
    const Size factor_width;
    const Word* factors;
    const int* local_v2;

    int capped_add(int a, int b) const { return b >= L-a ? L : a+b; }

    template<class Slice, class Edge>
    int incoming(Size q, const Slice& s, const Edge& e) const {
        const int src = s.first ? 0 : destination_shift[offsets[q-1]+e.src];
        const auto* f = factors + Size(e.factor)*factor_width;
        return capped_add(capped_add(src, local_v2[s.offset+e.power]), factor_v2(f,factor_width,L));
    }

public:
    int precision = 1;
    std::vector<int> unit_destination;
    std::vector<int> destination_shift;
    std::vector<Size> offsets;

    static int factor_v2(const Word* f, Size width, int precision_limit) {
        const Size used = std::min(width, (Size(precision_limit)+63)/64);
        for (Size j = 0; j < used; ++j) {
            if (f[j]) {
                const Size bits = j*64 + Size(__builtin_ctzll(f[j]));
                return int(std::min(bits, Size(precision_limit)));
            }
        }
        return precision_limit;
    }

    template<class Graph, class Edge>
    PrecisionPlan(int precision_limit, const Graph& graph, const Edge* edges,
                  Size fw, const Word* f, const int* power_v2, const int* recipe_ids)
        : L(precision_limit), factor_width(fw), factors(f), local_v2(power_v2) {
        if (!graph.uniform || L <= 0 || !fw) throw std::invalid_argument("invalid precision plan");
        offsets.reserve(graph.slices.size());
        Size count = 0;
        for (const auto& s : graph.slices) {
            if (s.destinations > destination_shift.max_size()-count)
                throw std::length_error("carry precision plan exceeds addressable storage");
            offsets.push_back(count);
            count += s.destinations;
        }
        destination_shift.assign(count,L);
        bool unit = true;
        for (Size q = 0; q < graph.slices.size(); ++q) {
            const auto& s = graph.slices[q];
            if (s.first) unit = true;
            unit = unit && s.count == 1;
            for (Size j = 0; j < s.count; ++j) {
                if (!edges || !factors || !local_v2 || !recipe_ids)
                    throw std::invalid_argument("missing carry precision inputs");
                const auto& e = edges[s.edge_begin+j];
                if (e.src >= s.sources || e.dst >= s.destinations || e.power >= s.num ||
                        local_v2[s.offset+e.power] < 0)
                    throw std::invalid_argument("invalid carry precision edge");
                const int v = incoming(q,s,e);
                int& dest = destination_shift[offsets[q]+e.dst];
                dest = std::min(dest,v);
                if (unit) {
                    const auto* factor = f + Size(e.factor)*fw;
                    unit = e.src == 0 && (s.last || e.dst == 0) && !recipe_ids[s.offset+e.power]
                        && factor[0] == 1 && std::all_of(factor+1,factor+fw,[](Word x){return x==0;});
                }
            }
            if (s.last) {
                // An entire path consisting of unit edges contributes exactly
                // one to its terminal moment, independently of the input.
                unit_destination.push_back(unit ? int(edges[s.edge_begin].dst) : -1);
                if (!unit) {
                    for (Size d = 0; d < s.destinations; ++d)
                        precision = std::max(precision,L-destination_shift[offsets[q]+d]);
                }
            }
        }
    }

    template<class Slice, class Edge>
    int edge_shift(Size q, const Slice& s, const Edge& e) const {
        const int v = incoming(q,s,e);
        return v == L ? L : v-destination_shift[offsets[q]+e.dst];
    }
};

} // namespace fc_contract
#endif
