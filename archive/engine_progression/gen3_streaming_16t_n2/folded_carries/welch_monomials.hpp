#ifndef FOLDED_CARRIES_WELCH_MONOMIALS_HPP
#define FOLDED_CARRIES_WELCH_MONOMIALS_HPP

#include "binary_frobenius.hpp"
#include "narrow_product.hpp"
#include "slot_workers.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <memory>
#include <vector>

namespace fc_powers {
// A certified bulk recipe c*A_i^u*A_(h+i)^v*B_i^r*B_(h+i)^s only
// needs P bits of its monomial after the integer coefficient c is divided.
// Every base squares between slots. Thus its monomial squares too, even if
// the supplied seed rows are arbitrary elements of the quotient ring.
class WelchMonomials {
    using Word = std::uint64_t;
    using Size = std::size_t;
    using Key = unsigned;
    using Row = std::vector<Word>;
    using Product = fc_contract::NarrowProduct;
    struct Symbol { Key key; Word scale; };
    struct Worker {
        Product kernel;
        Product::Snapshot snapshot;
        Row convolution, a, b;
        Worker(Size n, Word mask) : kernel(n,mask), convolution(2*n-1) {}
    };

    Size n, packed, last = 0;
    Word mask;
    std::vector<int> taps;
    std::map<Key,Row> orbit;
    std::vector<std::unique_ptr<Worker>> workers;
    std::vector<Symbol> nodes, selected;
    std::vector<Row*> advancing;
    Row output;

    void unpack(Word* dst, const Word* src, Word factor) const {
        if (!factor) { std::fill_n(dst,n,Word(0)); return; }
        if (mask==1) {
            for (Size i=0;i<n;++i) dst[i]=(src[i/64]>>(i%64))&1;
        } else {
            for (Size i=0;i<n;++i) dst[i]=(src[i]*factor)&mask;
        }
    }

    void reduce(Row& dst, Row& convolution, Size used) const {
        for (Size i=used;i-- > n;)
            for (int k : taps) convolution[i-n+Size(k)] -= convolution[i];
        if (mask==1) {
            dst.assign(packed,0);
            for (Size i=0; i<std::min(n,used); ++i)
                dst[i/64] |= (convolution[i]&1) << (i%64);
        } else {
            dst.resize(n);
            const Size count=std::min(n,used);
            for (Size i=0; i<count; ++i) dst[i]=convolution[i]&mask;
            std::fill(dst.begin()+count,dst.end(),0);
        }
    }

    void multiply(Row& dst, const Row& left, const Row& right, Worker& w) const {
        const Word* a=left.data();
        const Word* b=right.data();
        if (mask==1) {
            w.a.resize(n); w.b.resize(n);
            unpack(w.a.data(),a,1); unpack(w.b.data(),b,1);
            a=w.a.data(); b=w.b.data();
        }
        Size na=n,nb=n;
        while (na && !a[na-1]) --na;
        while (nb && !b[nb-1]) --nb;
        if (!na || !nb) { dst.assign(mask==1 ? packed : n,0); return; }
        w.kernel.product(w.convolution.data(),a,na,b,nb);
        reduce(dst,w.convolution,na+nb-1);
    }

    void square(Row& row, Worker& w) const {
        if (mask==1) {
            if (fc_field::frobenius(n,taps.data(),taps.size(),row.data(),1))
                throw std::invalid_argument("invalid binary Welch cursor");
            return;
        }
        Size used=n;
        while (used && !row[used-1]) --used;
        if (used<2) { row[0]=(row[0]*row[0])&mask; return; }
        if (w.kernel.caches(used,used)) {
            w.kernel.forward(w.snapshot,row.data(),used);
            w.kernel.from_snapshots(w.convolution.data(),w.snapshot,w.snapshot,2*used-1);
        } else {
            w.kernel.product(w.convolution.data(),row.data(),used,row.data(),used);
        }
        reduce(row,w.convolution,2*used-1);
    }

    // Only newly encountered monomials require multiplication. Prefer a pair
    // already present at the current slot to building a longer product chain.
    const Row& materialize(Key key) {
        auto found=orbit.find(key);
        if (found!=orbit.end()) return found->second;
        Key unit=1;
        while (!(key & (15*unit))) unit<<=4;
        const Row& a=materialize(key-unit);
        const Row& b=orbit.at(unit);
        Row& dst=orbit[key];
        multiply(dst,a,b,*workers.front());
        return dst;
    }

public:
    WelchMonomials(Size degree, int bits, const int* lower, int count,
                   const Word* const* seeds, const int* modes)
        : n(degree), packed((n+63)/64), mask(~Word(0)>>(64-bits)), taps(lower,lower+count) {
        std::sort(taps.begin(),taps.end());
        for (Size j=0; j<4; ++j) {
            const Size t=j/2;
            const Word* src=seeds[t];
            if (src && modes[t]==2) src+=(j%2)*n;
            auto& dst=orbit[1u<<(4*j)];
            dst.resize(mask==1 ? packed : n);
            if (!src) continue;
            if (mask==1) {
                for (Size k=0;k<n;++k) dst[k/64]|=(src[k]&1)<<(k%64);
            } else {
                for (Size k=0;k<n;++k) dst[k]=src[k]&mask;
            }
        }
    }

    // Validate the actual parent DAG and slot alphabet. Mixed-monomial nodes
    // or non-divisible scalar factors use the general evaluator instead.
    template<class Tables> const Word* slot(Size i, Size base_vec, const Tables& meta,
        const Word* mult, const int* shifts, fc_contract::SlotWorkers& pool) {
        const int nv=meta.vec_counts[i], first=meta.recipe_offsets[i], end=meta.recipe_offsets[i+1];
        const int out_first=meta.index_offsets[i], out_end=meta.index_offsets[i+1];
        if (nv!=4 || end<first || out_end<out_first) return nullptr;
        std::array<Key,4> unit{};
        std::array<Word,4> scales{};
        for (int v=0;v<nv;++v) {
            const Size vi=base_vec+Size(v);
            const int e=meta.term_offsets[vi];
            if (meta.term_offsets[vi+1]!=e+1) return nullptr;
            const int t=meta.term_stencil[e], j=meta.term_conj[e];
            if (t<0 || t>1 || (Size(j)!=i && Size(j)!=n/2+i)) return nullptr;
            unit[v]=1u<<(4*(2*t+int(Size(j)!=i)));
            scales[v]=mult[t];
        }
        nodes.clear();
        nodes.push_back({0,1});
        const int* ids=meta.needed_ids+first;
        auto index=[&](int id,int available) {
            if (id==0) return 0;
            const int* p=std::lower_bound(ids,ids+available,id);
            return p!=ids+available && *p==id ? static_cast<int>(p-ids)+1 : -1;
        };
        for (int k=first;k<end;++k) {
            const int e0=meta.parent_offsets[k], e1=meta.parent_offsets[k+1];
            if (e1<=e0 || meta.needed_ids[k]<=0 || meta.needed_ids[k]>=meta.recipe_sizes[i] ||
                (k>first && meta.needed_ids[k]<=meta.needed_ids[k-1])) return nullptr;
            Symbol sym{0,0};
            for (int e=e0;e<e1;++e) {
                const int p=index(meta.parent_prev[e],k-first), v=meta.parent_vec[e];
                if (p<0 || v<0 || v>=nv || (nodes[p].key & (15*unit[v]))==15*unit[v]) return nullptr;
                const Key key=nodes[p].key+unit[v];
                if (e!=e0 && key!=sym.key) return nullptr;
                sym.key=key;
                sym.scale+=nodes[p].scale*scales[v];
            }
            nodes.push_back(sym);
        }
        selected.clear();
        for (int k=out_first;k<out_end;++k) {
            const int p=index(meta.indices_flat[k],end-first), shift=shifts[k];
            if (p<0 || shift<0 || shift>=64 || (nodes[p].scale&((Word(1)<<shift)-1))) return nullptr;
            selected.push_back({nodes[p].key,(nodes[p].scale>>shift)&mask});
        }
        while (workers.size()<pool.size()) workers.emplace_back(std::make_unique<Worker>(n,mask));
        advancing.clear();
        for (auto& entry : orbit) advancing.push_back(&entry.second);
        while (last<i) {
            pool.run(advancing.size(),[&](Size worker,Size k){ square(*advancing[k],*workers[worker]); });
            ++last;
        }
        output.resize(fc_ring::detail::checked_product(selected.size(),n));
        for (Size j=0;j<selected.size();++j) {
            const auto s=selected[j];
            Word* dst=output.data()+j*n;
            if (!s.key || !s.scale) {
                std::fill_n(dst,n,Word(0)); dst[0]=s.scale;
            } else {
                unpack(dst,materialize(s.key).data(),s.scale);
            }
        }
        return output.data();
    }
};
}
#endif
