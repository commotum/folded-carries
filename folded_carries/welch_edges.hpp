#ifndef FOLDED_CARRIES_WELCH_EDGES_HPP
#define FOLDED_CARRIES_WELCH_EDGES_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

struct Edge {
    std::uint32_t src, dst, power, factor;
};

namespace welch {
struct LayerArc {
    std::uint16_t src, dst, recipe;
    int q, k;

    bool operator==(const LayerArc& x) const {
        return src==x.src && dst==x.dst && recipe==x.recipe && q==x.q && k==x.k;
    }
};

// Repeated bulk slices share a finite list of transitions. Only the degree
// i+1+q and the slot's selected recipe ranks vary as the slot advances.
struct EdgeTable {
    int h = 0;
    std::vector<std::vector<LayerArc>> shapes;
    std::vector<std::uint32_t> shape_by_layer, rank_by_slot;
    std::vector<std::vector<std::int16_t>> ranks;
    std::vector<std::array<std::uint32_t,6>> factor_ids;

    Edge at(std::size_t layer, std::size_t j) const {
        const std::uint32_t shape = shape_by_layer[layer];
        if (shape == 0) return {0,0,0,0}; // constant unit path
        const int slot = int(layer % std::size_t(h));
        const auto& arc = shapes[shape][j];
        const auto degree = std::uint32_t(std::int64_t(slot)+1+arc.q);
        const auto dst = slot+1==h ? degree : std::uint32_t(arc.dst);
        const auto power = std::uint32_t(ranks[rank_by_slot[slot]][arc.recipe]);
        const auto factor = slot==0 ? 0 : factor_ids[degree][arc.k];
        return {arc.src,dst,power,factor};
    }
};
}
#endif
