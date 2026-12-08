#ifndef FOLDED_CARRIES_NARROW_PRODUCT_HPP
#define FOLDED_CARRIES_NARROW_PRODUCT_HPP

#include "ring_rl.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <wmmintrin.h>
#endif

namespace fc_contract {

// Ordinary convolution at a small 2-adic precision. All coefficients are
// reduced by the caller after the product, in its original quotient ring.
class NarrowProduct {
    using Word = std::uint64_t;
    using Size = std::size_t;
    using Digit = std::uint16_t;
    using U32 = std::uint32_t;
public:
    class Snapshot {
        friend class NarrowProduct;
        const NarrowProduct* owner = nullptr;
        Size len = 0;
        std::vector<U32> spectrum;
        std::vector<Word> packed;
    public:
        bool empty() const { return !owner; }
    };

private:
    Snapshot left, right;
    const Size n;
    const Word mask;
    std::vector<Word> bits;
    std::vector<Digit> digits;
    bool binary = false;
    Size length = 0;
    static constexpr U32 small = fc_ring::detail::NttPlan::p0;
    static constexpr U32 large = fc_ring::detail::NttPlan::p2;
    fc_ring::detail::NttPrime<small> prime_small;
    fc_ring::detail::NttPrime<large> prime_large;
    bool small_prime = false;
    std::vector<U32> inverse;

    template<U32 P>
    void inverse_product(Word* out, const Snapshot& a, const Snapshot& b, Size used,
                         const fc_ring::detail::NttPrime<P>& prime) {
        for (Size i=0; i<length; ++i) inverse[i]=U32(Word(a.spectrum[i])*b.spectrum[i]%P);
        prime.template axis<true>(inverse.data(),length,length,1);
        for (Size i=0; i<used; ++i) out[i]=(Word(inverse[i])*prime.inverse_length%P)&mask;
    }

    static void pack_binary(Word* dst, const Word* a, Size len) {
        for (Size i=0; i<len; i+=64) {
            Word block = 0;
            for (Size j=0; j<std::min<Size>(64,len-i); ++j)
                block |= (a[i+j]&1)<<j;
            dst[i/64] = block;
        }
    }

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    __attribute__((target("pclmul,sse2")))
    static void binary_product(Word* dst, const Word* a, Size na, const Word* b, Size nb) {
        std::fill_n(dst,na+nb,Word(0));
        for (Size i=0; i<na; ++i) {
            const __m128i x = _mm_cvtsi64_si128(static_cast<long long>(a[i]));
            for (Size j=0; j<nb; ++j) {
                const __m128i y = _mm_cvtsi64_si128(static_cast<long long>(b[j]));
                const __m128i t = _mm_clmulepi64_si128(x,y,0);
                auto* d = reinterpret_cast<__m128i*>(dst+i+j);
                _mm_storeu_si128(d,_mm_xor_si128(_mm_loadu_si128(d),t));
            }
        }
    }
#endif

    // Bounded-width projections commute with Karatsuba addition and
    // subtraction. Widen to unsigned int before multiplication so promoted
    // 16-bit operands cannot overflow a signed int.
    static void digit_product(Digit* out, const Digit* a, const Digit* b,
                              Size len, Digit* scratch) {
        if (len<=40) {
            std::fill_n(out,2*len-1,Digit(0));
            for (Size i=0; i<len; ++i) {
                const unsigned x = a[i];
                for (Size j=0; j<len; ++j) out[i+j] = Digit(out[i+j]+x*b[j]);
            }
            return;
        }
        const Size h = (len+1)/2, t = len-h;
        digit_product(out,a,b,h,scratch);
        out[2*h-1] = 0;
        digit_product(out+2*h,a+h,b+h,t,scratch);
        Digit* sa=scratch;
        Digit* sb=sa+h;
        Digit* mid=sb+h;
        for (Size i=0; i<t; ++i) { sa[i]=Digit(a[i]+a[h+i]); sb[i]=Digit(b[i]+b[h+i]); }
        if (h!=t) { sa[t]=a[t]; sb[t]=b[t]; }
        digit_product(mid,sa,sb,h,mid+2*h-1);
        for (Size i=0; i<2*h-1; ++i) mid[i]=Digit(mid[i]-out[i]);
        for (Size i=0; i<2*t-1; ++i) mid[i]=Digit(mid[i]-out[2*h+i]);
        for (Size i=0; i<len-1; ++i) out[h+i]=Digit(out[h+i]+mid[i]);
    }

public:
    NarrowProduct(Size degree, Word coefficient_mask) : n(degree), mask(coefficient_mask) {
        if (n<32 || mask>std::numeric_limits<Digit>::max()) return;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if (mask==1 && __builtin_cpu_supports("pclmul")) {
            binary = true;
            bits.resize(2*(1+(n-1)/64));
            return;
        }
#endif
        // Only one residue is needed when every ordinary convolution cell
        // (at most n nonnegative products) is strictly less than its prime.
        // Division avoids overflow. N is bounded by the smaller root order.
        if (n >= 768 && n <= (1u<<23) && mask && n <= (large-1)/mask/mask) {
            length=1;
            while (length<2*n-1) length*=2;
            small_prime = n <= (small-1)/mask/mask;
            if (small_prime) prime_small.prepare(length,length);
            else prime_large.prepare(length,length);
            inverse.resize(length);
        }
        if (n > digits.max_size()/9) throw std::length_error("narrow convolution exceeds capacity");
        digits.resize(9*n);
    }

    bool enabled() const { return binary || !digits.empty(); }

    bool caches(Size na, Size nb) const {
        return binary || (length && std::min(na,nb)>16 && na+nb>=n);
    }

    void forward(Snapshot& snap, const Word* row, Size count) const {
        if (!count || count>n || (!binary && !length))
            throw std::invalid_argument("invalid narrow snapshot");
        if (binary) {
            snap.packed.resize(1+(count-1)/64);
            pack_binary(snap.packed.data(),row,count);
        } else {
            snap.spectrum.resize(length);
            for (Size i=0; i<count; ++i) snap.spectrum[i]=U32(row[i]&mask);
            std::fill(snap.spectrum.begin()+count,snap.spectrum.end(),0);
            if (small_prime) prime_small.axis<false>(snap.spectrum.data(),length,length,1);
            else prime_large.axis<false>(snap.spectrum.data(),length,length,1);
        }
        snap.owner=this;
        snap.len=count;
    }

    void from_snapshots(Word* out, const Snapshot& a, const Snapshot& b, Size used) {
        auto valid = [&](const Snapshot& s) {
            return s.owner==this && (binary ? s.packed.size()==1+(s.len-1)/64
                                            : s.spectrum.size()==length);
        };
        if (!valid(a) || !valid(b) || used!=a.len+b.len-1)
            throw std::invalid_argument("incompatible narrow snapshots");
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if (binary) {
            binary_product(bits.data(),a.packed.data(),a.packed.size(),b.packed.data(),b.packed.size());
            for (Size i=0; i<used; ++i) out[i]=(bits[i/64]>>(i%64))&1;
            return;
        }
#endif
        if (small_prime) inverse_product(out,a,b,used,prime_small);
        else inverse_product(out,a,b,used,prime_large);
    }

    void product(Word* out, const Word* a, Size na, const Word* b, Size nb) {
        if (!enabled() || !na || !nb || na>n || nb>n)
            throw std::invalid_argument("invalid narrow product dimensions");
        const Size used = na+nb-1;
        if (caches(na,nb)) {
            forward(left,a,na);
            forward(right,b,nb);
            from_snapshots(out,left,right,used);
            return;
        }
        const Size len=std::max(na,nb);
        Digit* da=digits.data(); Digit* db=da+len; Digit* result=db+len;
        for (Size i=0; i<na; ++i) da[i]=Digit(a[i]);
        for (Size i=0; i<nb; ++i) db[i]=Digit(b[i]);
        if (2*std::min(na,nb)<len) {
            std::fill_n(result,used,Digit(0));
            for (Size i=0; i<na; ++i) {
                const unsigned x=da[i];
                for (Size j=0; j<nb; ++j) result[i+j]=Digit(result[i+j]+x*db[j]);
            }
        } else {
            std::fill(da+na,da+len,Digit(0));
            std::fill(db+nb,db+len,Digit(0));
            digit_product(result,da,db,len,result+2*len);
        }
        for (Size i=0; i<used; ++i) out[i]=result[i]&mask;
    }
};
} // namespace fc_contract
#endif
