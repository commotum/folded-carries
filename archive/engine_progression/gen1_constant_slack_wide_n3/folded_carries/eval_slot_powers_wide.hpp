#ifndef FOLDED_CARRIES_EVAL_SLOT_POWERS_WIDE_HPP
#define FOLDED_CARRIES_EVAL_SLOT_POWERS_WIDE_HPP

#include "ring_rl.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

// Width-aware multiplier variant. Offsets count entries, never words.
// Recipe zero is the implicit unit. Each slot's needed_ids lists the other
// live nodes in increasing ID (topological) order. Parent IDs are slot-local.
extern "C" [[gnu::used]] inline int eval_slot_powers_wide_limbs(
    int n, int L, int lower_count, const int* lower, int h, int num_stencils,
    const std::uint64_t* conjugates, const std::uint64_t* multipliers,
    const int* vec_counts, const int* term_offsets, const int* term_stencil,
    const int* term_conj, const int* recipe_offsets, const int* needed_ids,
    const int* recipe_sizes, const int* parent_offsets, const int* parent_prev,
    const int* parent_vec, const int* index_offsets, const int* indices_flat,
    std::uint64_t* out_local_powers, int multiplier_words) noexcept {
    if (n <= 0 || L <= 0 || lower_count < 0 || h < 0 || num_stencils < 0 ||
        multiplier_words <= 0 || (lower_count && !lower)) return -1;
    if (!h) return 0;
    if (!vec_counts || !term_offsets || !recipe_offsets || !recipe_sizes ||
        !parent_offsets || !index_offsets || term_offsets[0] || recipe_offsets[0] ||
        parent_offsets[0] || index_offsets[0]) return -1;
    if (num_stencils && (!multipliers || !conjugates)) return -1;
    try {
        using word = std::uint64_t;
        using size = std::size_t;
        const fc_ring::RingRL ring(n, L, lower, lower_count);
        const size words = ring.words;
        const size max_words = std::vector<word>().max_size();
        const size width = size(multiplier_words);
        if (width > ring.W || size(n) > max_words / words ||
            size(num_stencils) > max_words / (size(n) * words)) return -1;
        std::optional<fc_ring::Workspace> ws;
        std::vector<word> coeff, values, product(words);
        std::vector<std::ptrdiff_t> degree;
        size base_vec = 0;
        for (int i = 0; i < h; ++i) {
            const int nv = vec_counts[i], first = recipe_offsets[i], end = recipe_offsets[i+1];
            const int out_begin = index_offsets[i], out_end = index_offsets[i+1];
            if (nv < 0 || base_vec + size(nv) > size(std::numeric_limits<int>::max()) ||
                recipe_sizes[i] < 1 || end < first || (end && !needed_ids) ||
                out_end < out_begin || (out_end && (!out_local_powers || !indices_flat)) ||
                size(out_end) > max_words / words) return -1;
            const size nodes = size(end - first) + 1;
            if (nodes > max_words / words || size(nv) > max_words / words) return -1;
            coeff.assign(size(nv)*words, 0);
            degree.resize(size(nv));
            for (int v = 0; v < nv; ++v) {
                const size flat = base_vec + size(v);
                const int begin = term_offsets[flat], stop = term_offsets[flat+1];
                if (stop < begin || (stop && (!term_stencil || !term_conj))) return -1;
                auto* acc = coeff.data() + size(v)*words;
                for (int k = begin; k < stop; ++k) {
                    const int t = term_stencil[k], j = term_conj[k];
                    if (t < 0 || t >= num_stencils || j < 0 || j >= n) return -1;
                    const auto* q = conjugates + (size(t)*size(n) + size(j))*words;
                    const auto* m = multipliers + size(t)*width;
                    if (width == 1) {
                        if (*m == 1) ring.add_inplace(acc, q);
                        else if (*m) ring.mul_add_scalar_u64(acc, q, *m);
                    } else {
                        ring.mul_add_scalar_limbs(acc, q, m, width);
                    }
                }
                degree[v] = ring.poly_degree(acc);
            }
            base_vec += size(nv);

            // IDs may be sparse in a very large recipe DAG. Store only the unit
            // and the caller's selected nodes. Parents must already be evaluated.
            values.assign(nodes*words, 0);
            ring.set_one(values.data());
            auto lookup = [&](int id, int evaluated_end) -> const word* {
                if (!id) return values.data();
                if (evaluated_end == first) return nullptr;
                const int* begin = needed_ids + first;
                const int* stop = needed_ids + evaluated_end;
                const int* found = std::lower_bound(begin, stop, id);
                if (found == stop || *found != id) return nullptr;
                return values.data() + (size(found - begin) + 1)*words;
            };
            int previous_id = 0;
            for (int k = first; k < end; ++k) {
                const int id = needed_ids[k], begin = parent_offsets[k], stop = parent_offsets[k+1];
                if (id <= previous_id || id >= recipe_sizes[i] || stop < begin ||
                    (stop && (!parent_prev || !parent_vec))) return -1;
                previous_id = id;
                auto* acc = values.data() + (size(k-first)+1)*words;
                for (int e = begin; e < stop; ++e) {
                    const int p = parent_prev[e], v = parent_vec[e];
                    const auto* prev = lookup(p, k);
                    if (!prev || v < 0 || v >= nv) return -1;
                    if (degree[v] < 0) continue;
                    const auto* c = coeff.data() + size(v)*words;
                    if (p == 0) ring.add_inplace(acc, c);
                    else if (degree[v] == 0) ring.mul_add_scalar_limbs(acc, prev, c, ring.W);
                    else {
                        if (!ws) ws.emplace(ring);
                        ring.mul_deg(product.data(), prev, c, degree[v], *ws);
                        ring.add_inplace(acc, product.data());
                    }
                }
            }
            for (int k = out_begin; k < out_end; ++k) {
                const auto* value = lookup(indices_flat[k], end);
                if (!value) return -1;
                std::copy_n(value, words, out_local_powers + size(k)*words);
            }
        }
        return 0;
    } catch (...) {
        return -1;
    }
}

extern "C" [[gnu::used]] inline int eval_slot_powers_wide(
    int n, int L, int lower_count, const int* lower, int h, int num_stencils,
    const std::uint64_t* conjugates, const std::uint64_t* multipliers,
    const int* vec_counts, const int* term_offsets, const int* term_stencil,
    const int* term_conj, const int* recipe_offsets, const int* needed_ids,
    const int* recipe_sizes, const int* parent_offsets, const int* parent_prev,
    const int* parent_vec, const int* index_offsets, const int* indices_flat,
    std::uint64_t* out_local_powers) noexcept {
    return eval_slot_powers_wide_limbs(n, L, lower_count, lower, h, num_stencils,
        conjugates, multipliers, vec_counts, term_offsets, term_stencil, term_conj,
        recipe_offsets, needed_ids, recipe_sizes, parent_offsets, parent_prev,
        parent_vec, index_offsets, indices_flat, out_local_powers, 1);
}

#endif
