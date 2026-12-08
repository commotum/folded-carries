#ifndef FOLDED_CARRIES_NARROW_STATE_HPP
#define FOLDED_CARRIES_NARROW_STATE_HPP

#include "narrow_product.hpp"
#include <array>
#include <optional>

namespace fc_contract {

struct NormalizedFactor {
    std::uint64_t weight;
    int product_bits;
};

// A normalized state modulo 2^P, P <= 8, fits in one byte per coefficient.
// Products and reductions may wrap modulo 256. Their requested low P bits
// agree with the exact integer computation through every subsequent edge.
class ByteStateContraction {
    using Size = std::size_t;
    using Word = std::uint64_t;
    using Byte = std::uint8_t;
    using Snap = NarrowProduct::Snapshot;
    const Size n;
    const int* lower;
    const int lower_count;
    const Word mask;
    const bool word_fold;
    NarrowProduct product;
    std::optional<NarrowProduct> parity;
    std::vector<Byte> next;
    std::vector<Word> tmp;
    std::vector<Size> degree;
    std::vector<Snap> sources, binary_sources;

    struct Term {
        const Snap* left;
        const Snap* right;
        Size used;
        Word weight;
    };
    std::vector<std::vector<Term>> terms;

    void reduce_add(Byte* dst, Size used, Word weight) {
        for (Size k=used; k-- > n;)
            for (int t=0; t<lower_count; ++t) tmp[k-n+lower[t]] -= tmp[k];
        for (Size k=0; k<std::min(n,used); ++k) dst[k] += Byte(tmp[k]*weight);
    }

    void finish_destination(Byte* dst, const std::vector<Term>& incoming) {
        const Word cap=product.weight_limit();
        for (Size first=0; first<incoming.size();) {
            Size end=first+1, used=incoming[first].used;
            Word weight=incoming[first].weight;
            while (end<incoming.size() && weight<=cap && incoming[end].weight<=cap-weight) {
                weight+=incoming[end].weight;
                used=std::max(used,incoming[end++].used);
            }
            if (end==first+1) {
                const auto& term=incoming[first];
                product.from_snapshots(tmp.data(),*term.left,*term.right,used);
                reduce_add(dst,used,term.weight);
            } else {
                for (Size j=first; j<end; ++j) {
                    const auto& term=incoming[j];
                    product.accumulate(*term.left,*term.right,term.weight,j==first);
                }
                product.finish(tmp.data(),used);
                reduce_add(dst,used,1);
            }
            first=end;
        }
    }

    void binary_reduce(Word* packed, Size used) const {
        if (used <= n) return;
        if (word_fold) {
            const unsigned off = unsigned(n%64);
            const Size count = (used+63)/64;
            for (Size j = (used-n+63)/64; j--;) {
                const Size k = n/64+j;
                Word high = packed[k] >> off;
                if (off && k+1 < count) high |= packed[k+1] << (64-off);
                for (int t=0; t<lower_count; ++t) {
                    const Size dst = j+Size(lower[t])/64;
                    const unsigned b = unsigned(lower[t])%64;
                    packed[dst] ^= high << b;
                    if (b) packed[dst+1] ^= high >> (64-b);
                }
            }
        } else {
            for (Size j=used; j-- > n;) {
                if (!((packed[j/64] >> (j%64)) & 1)) continue;
                for (int t=0; t<lower_count; ++t) {
                    const Size dst=j-n+Size(lower[t]);
                    packed[dst/64] ^= Word(1) << (dst%64);
                }
            }
        }
    }

    // A 256-entry table expands each eight carryless product bits directly
    // into coefficient lanes; no intermediate unpacked polynomial is needed.
    static void add_binary(Byte* dst, const Word* packed, Size count, Word w) {
        static constexpr auto digits = [] {
            std::array<std::array<Byte,8>,256> table{};
            for (Size j=0; j<256; ++j)
                for (unsigned b=0;b<8;++b) table[j][b]=Byte((j>>b)&1);
            return table;
        }();
        Size i=0;
        for (; i+8<=count; i+=8) {
            const auto& row = digits[(packed[i/64]>>(i%64))&255];
            for (unsigned b=0; b<8; ++b) dst[i+b] += Byte(row[b]*w);
        }
        for (; i<count; ++i) dst[i] += Byte(((packed[i/64]>>(i%64))&1)*w);
    }

public:
    ByteStateContraction(Size width, const int* exponents, int ntaps, Word coefficient_mask)
        : n(width), lower(exponents), lower_count(ntaps), mask(coefficient_mask),
          word_fold(width>=64 && (!ntaps || Size(*std::max_element(exponents,exponents+ntaps))<=width-64)),
          product(width,mask), tmp(2*width-1) {
        if (mask != 1) parity.emplace(n,1);
    }

    template<class Slice, class Edge, class Bank, class Factor>
    void slice(const Slice& s, const Edge* edges, Factor factor, Bank& local, Bank& binary_local,
               std::vector<Byte>& state, Byte* terminal, const int* final_map) {
        if (!s.last) next.assign(fc_ring::detail::checked_product(s.destinations,n),0);
        Byte* target = s.last ? terminal : next.data();
        const Byte one=1;
        degree.assign(s.sources,s.first ? 1 : Size(-1));
        terms.clear();
        sources.clear();
        binary_sources.clear();
        for (Size j=0; j<s.count; ++j) {
            const auto e = s.edge(edges,j);
            check_edge(s,e);
            const auto f = factor(e);
            if (!f.weight) continue;
            const Byte* a=s.first ? &one : state.data()+Size(e.src)*n;
            auto& na=degree[e.src];
            if (na == Size(-1)) {
                na=n;
                while (na && !(a[na-1]&mask)) --na;
            }
            if (!na) continue;
            const bool one_bit = f.product_bits == 1;
            auto& bank = one_bit ? binary_local : local;
            Size nb;
            const Word* b=bank.get(e.power,nb);
            if (!nb) continue;
            Byte* dst=target+Size(s.last ? final_map[e.dst] : int(e.dst))*n;
            if (nb==1) {
                const Byte scale=Byte(b[0]*f.weight);
                for (Size k=0; k<na; ++k) dst[k] += Byte(a[k]*scale);
            } else if (na==1) {
                const Byte scale=Byte(a[0]*f.weight);
                for (Size k=0; k<nb; ++k) dst[k] += Byte(b[k]*scale);
            } else {
                auto& kernel = one_bit && parity ? *parity : product;
                const Size used=na+nb-1;
                if (kernel.caches(na,nb)) {
                    auto& cache=one_bit && parity ? binary_sources : sources;
                    if (cache.empty()) cache.resize(s.sources);
                    auto& left=cache[e.src];
                    if (left.empty()) kernel.forward(left,a,na);
                    const auto& right=bank.spectrum(e.power,kernel,b,nb);
                    if (kernel.packed_binary()) {
                        auto* bits=kernel.packed_from_snapshots(left,right);
                        binary_reduce(bits,used);
                        add_binary(dst,bits,std::min(n,used),f.weight);
                        continue;
                    }
                    if (&kernel == &product && product.weight_limit()>1) {
                        const Size dest=Size(s.last ? final_map[e.dst] : int(e.dst));
                        if (dest>=terms.size()) terms.resize(dest+1);
                        terms[dest].push_back({&left,&right,used,f.weight});
                        continue;
                    }
                    kernel.from_snapshots(tmp.data(),left,right,used);
                } else if (kernel.enabled()) {
                    kernel.product(tmp.data(),a,na,b,nb);
                } else {
                    std::fill_n(tmp.data(),used,Word(0));
                    for (Size x=0; x<na; ++x)
                        for (Size y=0; y<nb; ++y) tmp[x+y] += a[x]*b[y];
                }
                reduce_add(dst,used,f.weight);
            }
        }
        for (Size d=0; d<terms.size(); ++d) finish_destination(target+d*n,terms[d]);
        if (!s.last) state.swap(next);
    }
};
}
#endif
