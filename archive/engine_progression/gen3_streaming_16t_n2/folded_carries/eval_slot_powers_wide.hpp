#ifndef FOLDED_CARRIES_EVAL_SLOT_POWERS_WIDE_HPP
#define FOLDED_CARRIES_EVAL_SLOT_POWERS_WIDE_HPP

#include "ring_rl.hpp"
#include "narrow_product.hpp"
#include "wide_dispatch.hpp"
#include "welch_monomials.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

namespace fc_powers {
using word = std::uint64_t;
using size = std::size_t;

struct RecipeTables {
    const int *vec_counts, *term_offsets, *term_stencil, *term_conj;
    const int *recipe_offsets, *needed_ids, *recipe_sizes, *parent_offsets;
    const int *parent_prev, *parent_vec, *index_offsets, *indices_flat;

    void validate() const {
        if (!vec_counts || !term_offsets || !recipe_offsets || !recipe_sizes ||
            !parent_offsets || !index_offsets || term_offsets[0] || recipe_offsets[0] ||
            parent_offsets[0] || index_offsets[0])
            throw std::invalid_argument("invalid slot offsets");
    }
};

// The same topological evaluator serves both the packed-table ABI and the
// slot-major runner. Scratch is retained between slots and dies after the query.
class SlotEvaluator : private RecipeTables {
    const fc_ring::RingRL& ring;
    const size words, width, max_words = std::vector<word>().max_size();
    const int n, num_stencils;
    const word* const* conjugates;
    const int* repeated;
    const word* multipliers;
    std::optional<fc_ring::Workspace> ws;
    const fc_wide::Backend backend;
    std::unique_ptr<fc_teich::FermatProduct> fermat;
    fc_contract::NarrowProduct narrow;
    std::vector<word> coeff, values, product, local, convolution;
    // Mode 2 borrows [C_0,C_h,C_2h]. Only the first two rows advance.
    std::vector<std::vector<word>> cursors;
    fc_contract::NarrowProduct::Snapshot square_snapshot;
    std::vector<std::ptrdiff_t> degree;
    size base_vec = 0, cursor_slot = 0;
    std::optional<WelchMonomials> monomials;

    void advance(word* x) {
        if (!ws) ws.emplace(ring);
        const size count = size(ring.poly_degree(x)+1);
        if (count < 2 || !narrow.enabled()) {
            ring.square(x,x,*ws);
            return;
        }
        if (narrow.caches(count,count)) {
            narrow.forward(square_snapshot,x,count);
            narrow.from_snapshots(convolution.data(),square_snapshot,square_snapshot,2*count-1);
        } else {
            narrow.product(convolution.data(),x,count,x,count);
        }
        ring.reduce_product(x,convolution.data(),2*count-1,*ws);
    }

    const word* row(int stencil, int conjugate, size slot) const {
        const word* table = conjugates[stencil];
        if (!table) return nullptr;
        if (!repeated || repeated[stencil] == 0) return table+size(conjugate)*words;
        if (repeated[stencil] == 1) return table;
        const size h = size(n)/2, j = size(conjugate);
        if (j == slot) return cursors[stencil].data();
        if (j == h+slot) return cursors[stencil].data()+words;
        if (!slot && j == 2*h) return table+2*words;
        throw std::invalid_argument("unexpected Welch conjugate index");
    }
public:
    SlotEvaluator(const fc_ring::RingRL& r, int stencils, const word* const* orbits,
                  const int* repeated_rows, const word* mult, int mult_width, const RecipeTables& meta)
        : RecipeTables(meta), ring(r), words(r.words), width(size(mult_width)),
          n(int(r.n)), num_stencils(stencils), conjugates(orbits), repeated(repeated_rows),
          multipliers(mult), backend(fc_wide::choose_product(r)),
          narrow(r.n, r.W == 1 ? r.top_mask : ~word(0)), product(words) {
        validate();
        if (mult_width <= 0 || width > ring.W || stencils < 0 ||
            size(n) > max_words / words || (stencils && (!orbits || !mult)) ||
            size(stencils) > max_words/width)
            throw std::invalid_argument("invalid conjugate table dimensions");
        if (narrow.enabled()) convolution.resize(2*ring.n-1);
        if (backend == fc_wide::Backend::fermat) fermat = fc_teich::make_fermat_product(ring);
        for (int t = 0; repeated && t < stencils; ++t) {
            if (repeated[t] == 0 || repeated[t] == 1) continue;
            if (repeated[t] != 2 || ring.W != 1 || n < 5 || n%2 == 0 || !orbits[t])
                throw std::invalid_argument("invalid Welch orbit mode");
            if (cursors.empty()) cursors.resize(stencils);
            auto& x = cursors[t];
            x.assign(orbits[t],orbits[t]+2*words);
            for (auto& c : x) c &= ring.top_mask;
        }
    }

    const word* normalized_slot(size i, const int* shifts, fc_contract::SlotWorkers& pool,
            int bits, const int* lower, int count) {
        if (i && n >= 257 && bits<=16 && count>0 && num_stencils==2 && width==1 &&
            !cursors.empty() && vec_counts[i]==4 && term_stencil && term_conj &&
            needed_ids && parent_prev && parent_vec && indices_flat) {
            bool eligible=true;
            for (int t=0;t<2;++t) {
                if (!conjugates[t] || repeated[t]==2) continue;
                eligible = eligible && repeated[t]==1 && conjugates[t][0]<=1 &&
                    std::all_of(conjugates[t]+1,conjugates[t]+words,[](word c){return c==0;});
            }
            if (eligible) {
                if (!monomials) monomials.emplace(n,bits,lower,count,conjugates,repeated);
                if (const word* local_rows=monomials->slot(i,base_vec,
                        static_cast<const RecipeTables&>(*this),multipliers,shifts,pool)) {
                    base_vec+=4;
                    return local_rows;
                }
            }
        }
        return slot(i,nullptr,shifts);
    }

    // Called in increasing slot order. In the narrow path the caller provides
    // a certified divisor 2^s for each selected recipe and needs one limb of
    // its quotient. Checking the actual low bits also detects ABI misuse.
    const word* slot(size i, word* output = nullptr, const int* shifts = nullptr) {
        while (cursor_slot < i) {
            ++cursor_slot;
            for (auto& x : cursors) {
                if (x.empty()) continue;
                advance(x.data());
                advance(x.data()+words);
            }
        }
        const int nv = vec_counts[i], first = recipe_offsets[i], end = recipe_offsets[i+1];
        const int out_begin = index_offsets[i], out_end = index_offsets[i+1];
        if (nv < 0 || base_vec + size(nv) > size(std::numeric_limits<int>::max()) ||
            recipe_sizes[i] < 1 || end < first || (end && !needed_ids) ||
            out_end < out_begin || (out_end && !indices_flat) ||
            size(out_end) > max_words / words) throw std::invalid_argument("invalid slot recipe metadata");
        const size nodes = size(end - first) + 1;
        if (nodes > max_words / words || size(nv) > max_words / words) throw std::invalid_argument("invalid slot recipe metadata");
        coeff.assign(size(nv)*words, 0);
        degree.resize(size(nv));
        for (int v = 0; v < nv; ++v) {
            const size flat = base_vec + size(v);
            const int begin = term_offsets[flat], stop = term_offsets[flat+1];
            if (stop < begin || (stop && (!term_stencil || !term_conj))) throw std::invalid_argument("invalid slot recipe metadata");
            auto* acc = coeff.data() + size(v)*words;
            for (int k = begin; k < stop; ++k) {
                const int t = term_stencil[k], j = term_conj[k];
                if (t < 0 || t >= num_stencils || j < 0 || j >= n) throw std::invalid_argument("invalid slot recipe metadata");
                const auto* q = row(t,j,i);
                if (!q) continue;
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
                (stop && (!parent_prev || !parent_vec))) throw std::invalid_argument("invalid slot recipe metadata");
            previous_id = id;
            auto* acc = values.data() + (size(k-first)+1)*words;
            for (int e = begin; e < stop; ++e) {
                const int p = parent_prev[e], v = parent_vec[e];
                const auto* prev = lookup(p, k);
                if (!prev || v < 0 || v >= nv) throw std::invalid_argument("invalid slot recipe metadata");
                if (degree[v] < 0) continue;
                const auto* c = coeff.data() + size(v)*words;
                if (p == 0) ring.add_inplace(acc, c);
                else if (degree[v] == 0) ring.mul_add_scalar_limbs(acc, prev, c, ring.W);
                else {
                    if (!ws) ws.emplace(ring);
                    const auto da = ring.poly_degree(prev);
                    if (da < 0) continue;
                    if (narrow.enabled() && da > 8 && degree[v] > 8) {
                        narrow.product(convolution.data(),prev,size(da+1),c,size(degree[v]+1));
                        ring.reduce_product(product.data(),convolution.data(),size(da+degree[v]+1),*ws);
                    } else if (fermat && size(da+1) > ring.n/2 && size(degree[v]+1) > ring.n/2)
                        fermat->mul(product.data(), prev, c, *ws);
                    else if ((backend == fc_wide::Backend::karatsuba || (ring.W<=2 && ring.n<=512))
                             && da > 8 && degree[v] > 8)
                        ring.mul_karatsuba(product.data(), prev, c, size(da+1), size(degree[v]+1), *ws);
                    else ring.mul_deg(product.data(), prev, c, degree[v], *ws);
                    ring.add_inplace(acc, product.data());
                }
            }
        }
        const size row_words = shifts ? ring.n : words;
        if (!output) {
            local.resize(size(out_end-out_begin)*row_words);
            output = local.data();
        }
        for (int k = out_begin; k < out_end; ++k) {
            const auto* value = lookup(indices_flat[k], end);
            if (!value) throw std::invalid_argument("missing selected recipe");
            auto* dest = output + size(k-out_begin)*row_words;
            if (!shifts) {
                std::copy_n(value, words, dest);
                continue;
            }
            const int s = shifts[k];
            if (s < 0 || s >= int(ring.L))
                throw std::invalid_argument("local normalization exceeds precision");
            if (s == 0 && ring.W == 1) {
                std::copy_n(value, words, dest);
                continue;
            }
            const size skip = size(s)/64;
            const unsigned shift = unsigned(s)%64;
            const word mask = (word(1) << shift)-1;
            for (size j = 0; j < ring.n; ++j, value += ring.W) {
                if ((value[skip] & mask) ||
                    std::any_of(value, value+skip, [](word w){ return w != 0; }))
                    throw std::invalid_argument("inexact local normalization");
                dest[j] = value[skip] >> shift;
                if (shift && skip+1 < ring.W)
                    dest[j] |= value[skip+1] << (64-shift);
            }
        }
        return output;
    }
};
} // namespace fc_powers

// Packed compatibility ABI. Each orbit is a contiguous n-by-n-by-W table.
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
        const fc_ring::RingRL ring(n, L, lower, lower_count);
        const auto max_words = std::vector<std::uint64_t>().max_size();
        if (std::size_t(n) > max_words/ring.words) return -1;
        const auto orbit_words = std::size_t(n)*ring.words;
        if (std::size_t(num_stencils) > max_words/orbit_words) return -1;
        std::vector<const std::uint64_t*> orbits(num_stencils);
        for (int t = 0; t < num_stencils; ++t) orbits[t] = conjugates+std::size_t(t)*orbit_words;
        fc_powers::SlotEvaluator eval(ring,num_stencils,orbits.data(),nullptr,multipliers,
            multiplier_words,{vec_counts,term_offsets,term_stencil,term_conj,recipe_offsets,
            needed_ids,recipe_sizes,parent_offsets,parent_prev,parent_vec,index_offsets,indices_flat});
        for (int i = 0; i < h; ++i) {
            if (index_offsets[i+1] && !out_local_powers) return -1;
            auto* dst = out_local_powers ? out_local_powers+std::size_t(index_offsets[i])*ring.words : nullptr;
            eval.slot(std::size_t(i),dst);
        }
        return 0;
    } catch (...) { return -1; }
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
