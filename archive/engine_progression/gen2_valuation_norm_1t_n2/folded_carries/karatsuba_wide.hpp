#ifndef FOLDED_CARRIES_KARATSUBA_WIDE_HPP
#define FOLDED_CARRIES_KARATSUBA_WIDE_HPP

#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

namespace fc_ring::karatsuba {
using Word = std::uint64_t;
using Size = std::size_t;
using Wide = unsigned __int128;

// W=0 selects the runtime limb count. Fixed widths expose the triangular
// multiply to the compiler. Discard the last carry in every row: terms
// with i+j >= W vanish in Z/2^(64W), including for noncanonical operands.
template<Size W>
struct Product {
    const Size width;
    Size limbs() const { return W ? W : width; }
    Size leaf() const { return limbs() <= 4 ? 12 : 8; }

    void add(Word* dst, const Word* a, const Word* b) const {
        Word carry = 0;
        for (Size i = 0; i < limbs(); ++i) {
            const Wide v = Wide(a[i]) + b[i] + carry;
            dst[i] = Word(v);
            carry = Word(v >> 64);
        }
    }

    void sub(Word* a, const Word* b) const {
        Word borrow = 0;
        for (Size i = 0; i < limbs(); ++i) {
            const Wide v = Wide(a[i]) - b[i] - borrow;
            a[i] = Word(v);
            borrow = Word(v >> 127);
        }
    }

    void mac(Word* dst, const Word* a, const Word* b) const {
        const Size w = limbs();
        for (Size i = 0; i < w; ++i) {
            Word carry = 0;
            for (Size j = 0; j+1 < w-i; ++j) {
                // (2^64-1)^2 + 2*(2^64-1) = 2^128-1.
                const Wide v = Wide(a[i])*b[j] + carry + dst[i+j];
                dst[i+j] = Word(v);
                carry = Word(v >> 64);
            }
            dst[w-1] += a[i]*b[w-i-1] + carry;
        }
    }

    void run(Word* out, const Word* a, const Word* b, Size na, Size nb,
             Word* scratch) const {
        const Size w = limbs(), half = (na+1)/2;
        if (nb <= leaf() || nb <= half) {
            std::fill_n(out, (na+nb-1)*w, Word(0));
            for (Size i = 0; i < na; ++i)
                for (Size j = 0; j < nb; ++j)
                    mac(out+(i+j)*w, a+i*w, b+j*w);
            return;
        }
        const Size ha = na-half, hb = nb-half;
        run(out, a, b, half, half, scratch);
        std::fill_n(out+(2*half-1)*w, w, Word(0));
        run(out+2*half*w, a+half*w, b+half*w, ha, hb, scratch);

        Word* sa = scratch;
        Word* sb = sa+half*w;
        Word* mid = sb+half*w;
        for (Size i = 0; i < ha; ++i) add(sa+i*w,a+i*w,a+(half+i)*w);
        for (Size i = 0; i < hb; ++i) add(sb+i*w,b+i*w,b+(half+i)*w);
        std::copy_n(a+ha*w,(half-ha)*w,sa+ha*w);
        std::copy_n(b+hb*w,(half-hb)*w,sb+hb*w);
        run(mid,sa,sb,half,half,mid+(2*half-1)*w);
        for (Size i = 0; i < 2*half-1; ++i) sub(mid+i*w,out+i*w);
        for (Size i = 0; i < ha+hb-1; ++i) sub(mid+i*w,out+(2*half+i)*w);
        // deg(a0*b1 + a1*b0) <= half + ha - 2 = na-2.
        for (Size i = 0; i < na-1; ++i) add(out+(half+i)*w,out+(half+i)*w,mid+i*w);
    }
};

inline void convolve(Word* out, const Word* a, const Word* b, Size na, Size nb,
                     Size w, std::vector<Word>& scratch) {
    // Each active level holds two half-length operands and their product.
    // The deepest recursive call always has length <= ceil(na/2).
    Size words = 0;
    for (Size k = na; k > 8; k = (k+1)/2) {
        const Size half = (k+1)/2;
        if (half > (scratch.max_size()-words)/w/4)
            throw std::length_error("Karatsuba scratch exceeds addressable storage");
        words += (4*half-1)*w;
    }
    if (words > scratch.size()) scratch.resize(words);
    switch (w) {
    case 1: Product<1>{w}.run(out,a,b,na,nb,scratch.data()); break;
    case 2: Product<2>{w}.run(out,a,b,na,nb,scratch.data()); break;
    case 3: Product<3>{w}.run(out,a,b,na,nb,scratch.data()); break;
    case 4: Product<4>{w}.run(out,a,b,na,nb,scratch.data()); break;
    case 8: Product<8>{w}.run(out,a,b,na,nb,scratch.data()); break;
    default: Product<0>{w}.run(out,a,b,na,nb,scratch.data()); break;
    }
}
} // namespace fc_ring::karatsuba

#endif
