#ifndef FOLDED_CARRIES_NARROW_PRODUCT_HPP
#define FOLDED_CARRIES_NARROW_PRODUCT_HPP

#include "ring_rl.hpp"
#include "narrow_ntt.hpp"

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
    // The explicit choices are also used to cross-check the two exact kernels.
    enum class BinaryMethod { automatic, pclmul, ntt };

    class Snapshot {
        friend class NarrowProduct;
        Size degree = 0;
        Word coefficient_mask = 0;
        bool packed_binary = false;
        Size len = 0;
        std::vector<U32> spectrum;
        std::vector<Word> packed;
    public:
        bool empty() const { return !degree; }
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

    template<bool Inverse, U32 P>
    void transform(U32* data, const fc_ring::detail::NttPrime<P>& prime) const {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if constexpr (P == small) {
            if (length >= 16 && __builtin_cpu_supports("avx2")) {
                simd_ntt::transform<Inverse>(data,length,prime);
                return;
            }
        }
#endif
        prime.template axis<Inverse>(data,length,length,1);
    }

    template<U32 P>
    void inverse_product(Word* out, const Snapshot& a, const Snapshot& b, Size used,
                         const fc_ring::detail::NttPrime<P>& prime) {
        accumulate_products<P>(a,b,1,true);
        finish_sum(out,used,prime);
    }

    template<class Source>
    static void pack_binary(Word* dst, const Source* a, Size len) {
        for (Size i=0; i<len; i+=64) {
            Word block = 0;
            for (Size j=0; j<std::min<Size>(64,len-i); ++j)
                block |= Word(a[i+j]&1)<<j;
            dst[i/64] = block;
        }
    }

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    __attribute__((target("pclmul,sse2")))
    static void binary_product(Word* dst, const Word* a, Size na, const Word* b, Size nb) {
        // Products on one diagonal contribute the same two output words.
        // Accumulating in registers avoids overlapping 128-bit stores.
        Word carry = 0;
        for (Size k=0; k<na+nb-1; ++k) {
            __m128i sum = _mm_setzero_si128();
            const Size first = k >= nb ? k+1-nb : 0;
            const Size end = std::min(k+1,na);
            for (Size i=first; i<end; ++i) {
                const auto x = _mm_cvtsi64_si128(static_cast<long long>(a[i]));
                const auto y = _mm_cvtsi64_si128(static_cast<long long>(b[k-i]));
                sum = _mm_xor_si128(sum,_mm_clmulepi64_si128(x,y,0));
            }
            dst[k] = carry ^ Word(_mm_cvtsi128_si64(sum));
            carry = Word(_mm_cvtsi128_si64(_mm_srli_si128(sum,8)));
        }
        dst[na+nb-1] = carry;
    }

    static constexpr Size binary_leaf = 12;

    // Compare the Karatsuba leaf work with the padded transform geometry.
    // On a 2950X the packed kernel won at 100k, 500k and 1M, and p0 won
    // at 2M and 4M. Padding discontinuities make a degree cutoff inaccurate.
    static bool prefer_packed(Size degree) {
        if (degree <= 100001 || degree > (Size(1)<<25)) return true;
        const Size words = 1+(degree-1)/64;
        Size longest=words, divisor=1;
        double leaves=1;
        while (longest>binary_leaf) {
            longest=(longest+1)/2;
            divisor*=2;
            leaves*=3;
        }
        Size points=1, stages=0;
        while (points<2*degree-1) { points*=2; ++stages; }
        const double mean=double(words)/double(divisor);
        const double cost=__builtin_cpu_supports("avx2") ? 3.8 : 2.6;
        return cost*leaves*mean*mean < double(points)*double(stages);
    }

    static Size binary_workspace(Size words) {
        Size scratch=0;
        while (words>binary_leaf) {
            words=(words+1)/2;
            scratch+=4*words;
        }
        return scratch;
    }

    // The low and high products stay in the result. Finish the middle
    // cross-term before XORing it into the overlapping result range.
    static void binary_karatsuba(Word* out, const Word* a, const Word* b,
                                 Size len, Word* scratch) {
        if (len <= binary_leaf) {
            binary_product(out,a,len,b,len);
            return;
        }
        const Size h = (len+1)/2, t = len-h;
        binary_karatsuba(out,a,b,h,scratch);
        binary_karatsuba(out+2*h,a+h,b+h,t,scratch);
        Word* sa = scratch;
        Word* sb = sa+h;
        Word* mid = sb+h;
        for (Size i=0; i<t; ++i) {
            sa[i] = a[i]^a[h+i];
            sb[i] = b[i]^b[h+i];
        }
        if (h!=t) { sa[t]=a[t]; sb[t]=b[t]; }
        binary_karatsuba(mid,sa,sb,h,mid+2*h);
        for (Size i=0; i<2*h; ++i) mid[i] ^= out[i];
        for (Size i=0; i<2*t; ++i) mid[i] ^= out[2*h+i];
        for (Size i=0; i<len; ++i) out[h+i] ^= mid[i];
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
    // With this total integer weight, every cell of the ordinary convolution
    // fits strictly below the prime and its low bits survive reconstruction.
    Word weight_limit() const {
        return length ? (Word(small_prime ? small : large)-1)/n/mask/mask : 0;
    }

private:
    template<U32 P>
    void accumulate_products(const Snapshot& a, const Snapshot& b, Word weight, bool first) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if constexpr (P == small) {
            if (__builtin_cpu_supports("avx2")) {
                simd_ntt::accumulate(inverse.data(),a.spectrum.data(),b.spectrum.data(),length,
                                     U32(weight),first);
                return;
            }
        }
#endif
        for (Size i=0; i<length; ++i) {
            const Word prod=Word(a.spectrum[i])*b.spectrum[i]%P;
            const U32 term=U32(prod*weight%P);
            if (first) inverse[i]=term;
            else {
                const U32 sum=inverse[i]+term;
                inverse[i]=sum >= P ? sum-P : sum;
            }
        }
    }

    template<U32 P> void finish_sum(Word* out, Size used, const fc_ring::detail::NttPrime<P>& prime) {
        transform<true>(inverse.data(),prime);
        // length divides P-1. Adding k*P, k=-x mod length, makes x
        // divisible by length. For x<2P the quotient can reach P only
        // when k=length-1 and x>=P.
        const auto shift=unsigned(__builtin_ctzll(length));
        const U32 low=U32(length-1), scale=(P-1)>>shift;
        for (Size i=0; i<used; ++i) {
            const U32 x=inverse[i], k=(-x)&low;
            const U32 result=((x+k)>>shift) + k*scale - (x>=P && k==low ? P : 0);
            out[i]=result&mask;
        }
    }

public:
    void accumulate(const Snapshot& a, const Snapshot& b, Word weight, bool first) {
        if (!length || a.coefficient_mask!=mask || b.coefficient_mask!=mask ||
                a.spectrum.size()!=length || b.spectrum.size()!=length || weight>weight_limit())
            throw std::invalid_argument("incompatible narrow spectral term");
        if (small_prime) accumulate_products<small>(a,b,weight,first);
        else accumulate_products<large>(a,b,weight,first);
    }

    void finish(Word* out, Size used) {
        if (small_prime) finish_sum(out,used,prime_small);
        else finish_sum(out,used,prime_large);
    }

    static bool has_pclmul() {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        return __builtin_cpu_supports("pclmul");
#else
        return false;
#endif
    }

    static bool packed_binary_product(Word* out, const Word* a, const Word* b, Size words) {
        if (!out || !a || !b || !words || words > std::vector<Word>().max_size()/8)
            throw std::invalid_argument("invalid packed product dimensions");
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if (has_pclmul()) {
            std::vector<Word> scratch(binary_workspace(words));
            binary_karatsuba(out,a,b,words,scratch.data());
            return true;
        }
#endif
        return false;
    }

    NarrowProduct(Size degree, Word coefficient_mask, BinaryMethod method = BinaryMethod::automatic)
        : n(degree), mask(coefficient_mask) {
        if (method != BinaryMethod::automatic && (mask != 1 || n < 32))
            throw std::invalid_argument("invalid binary convolution request");
        if (n<32 || mask>std::numeric_limits<Digit>::max()) return;
        if (method == BinaryMethod::pclmul && !has_pclmul())
            throw std::invalid_argument("PCLMUL unavailable");
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if (mask==1 && has_pclmul() && (method == BinaryMethod::pclmul ||
                (method == BinaryMethod::automatic && prefer_packed(n)))) {
            binary = true;
            const Size words = 1+(n-1)/64;
            bits.resize(2*words+binary_workspace(words));
            left.packed.reserve(words);
            right.packed.reserve(words);
            return;
        }
#endif
        // Only one residue is needed when every ordinary convolution cell
        // (at most n nonnegative products) is strictly less than its prime.
        // Division avoids overflow. N is bounded by the smaller root order.
        Size ntt_min = 768;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        // Reusing p0 snapshots already wins at 501 on AVX2.
        if (__builtin_cpu_supports("avx2")) ntt_min=384;
#endif
        if ((n >= ntt_min || method == BinaryMethod::ntt) && n <= (Size(1)<<25) &&
                mask && n <= (large-1)/mask/mask) {
            length=1;
            while (length<2*n-1) length*=2;
            small_prime = n <= (small-1)/mask/mask;
            if (small_prime) prime_small.prepare(length,length);
            else prime_large.prepare(length,length);
            inverse.resize(length);
            left.spectrum.reserve(length);
            right.spectrum.reserve(length);
        }
        if (method == BinaryMethod::ntt && (!length || !small_prime))
            throw std::invalid_argument("binary NTT exceeds exact single-prime capacity");
        if (n > digits.max_size()/9) throw std::length_error("narrow convolution exceeds capacity");
        digits.resize(9*n);
    }

    bool enabled() const { return binary || !digits.empty(); }

    bool caches(Size na, Size nb) const {
        return binary || (length && std::min(na,nb)>16 && na+nb>=n);
    }

    template<class Source>
    void forward(Snapshot& snap, const Source* row, Size count) const {
        if (!count || count>n || (!binary && !length))
            throw std::invalid_argument("invalid narrow snapshot");
        if (binary) {
            const Size used_words = 1+(count-1)/64;
            snap.packed.resize(1+(n-1)/64);
            pack_binary(snap.packed.data(),row,count);
            std::fill(snap.packed.begin()+used_words,snap.packed.end(),Word(0));
        } else {
            snap.spectrum.resize(length);
            for (Size i=0; i<count; ++i) snap.spectrum[i]=U32(row[i]&mask);
            std::fill(snap.spectrum.begin()+count,snap.spectrum.end(),0);
            if (small_prime) transform<false>(snap.spectrum.data(),prime_small);
            else transform<false>(snap.spectrum.data(),prime_large);
        }
        snap.degree=n;
        snap.coefficient_mask=mask;
        snap.packed_binary=binary;
        snap.len=count;
    }

    bool packed_binary() const { return binary; }

    // A caller reducing in F_2 can consume this packed convolution directly.
    // The buffer belongs to the worker's kernel until its next multiplication.
    Word* packed_from_snapshots(const Snapshot& a, const Snapshot& b) {
        if (!binary || !a.packed_binary || !b.packed_binary || a.degree != n || b.degree != n)
            throw std::invalid_argument("incompatible packed binary snapshots");
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        const Size na=1+(a.len-1)/64, nb=1+(b.len-1)/64;
        if (std::min(na,nb) <= binary_leaf) {
            binary_product(bits.data(),a.packed.data(),na,b.packed.data(),nb);
        } else {
            const Size len=std::max(na,nb);
            binary_karatsuba(bits.data(),a.packed.data(),b.packed.data(),len,bits.data()+2*len);
        }
        return bits.data();
#else
        throw std::invalid_argument("packed binary product unavailable");
#endif
    }

    void from_snapshots(Word* out, const Snapshot& a, const Snapshot& b, Size used) {
        if (used!=a.len+b.len-1) throw std::invalid_argument("incompatible snapshot extent");
        if (binary) {
            auto* packed = packed_from_snapshots(a,b);
            for (Size i=0; i<used; ++i) out[i]=(packed[i/64]>>(i%64))&1;
            return;
        }
        auto valid = [&](const Snapshot& s) {
            return s.degree==n && s.coefficient_mask==mask && !s.packed_binary &&
                   s.spectrum.size()==length;
        };
        if (!valid(a) || !valid(b)) throw std::invalid_argument("incompatible narrow snapshots");
        if (small_prime) inverse_product(out,a,b,used,prime_small);
        else inverse_product(out,a,b,used,prime_large);
    }

    template<class Left, class Right>
    void product(Word* out, const Left* a, Size na, const Right* b, Size nb) {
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
