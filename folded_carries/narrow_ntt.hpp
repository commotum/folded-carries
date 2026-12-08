#ifndef FOLDED_CARRIES_NARROW_NTT_HPP
#define FOLDED_CARRIES_NARROW_NTT_HPP

#include "ring_rl.hpp"

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
namespace fc_contract {
namespace simd_ntt {
#define FC_AVX2 __attribute__((target("avx2")))
using Root = fc_ring::detail::NttRoot;
constexpr std::uint32_t prime = fc_ring::detail::NttPlan::p0;
using Plan = fc_ring::detail::NttPrime<prime>;
using Vec = __m256i;

FC_AVX2 inline Vec load(const void* p) { return _mm256_loadu_si256(static_cast<const Vec*>(p)); }
FC_AVX2 inline void store(void* p, Vec x) { _mm256_storeu_si256(static_cast<Vec*>(p),x); }
FC_AVX2 inline Vec add(Vec a, Vec b) { return _mm256_add_epi32(a,b); }
FC_AVX2 inline Vec sub(Vec a, Vec b) { return _mm256_sub_epi32(a,b); }
FC_AVX2 inline Vec reduce(Vec a) {
    return _mm256_min_epu32(a,sub(a,_mm256_set1_epi32(2*prime)));
}

// Shoup's product with fixed w. Reassemble the high halves of eight unsigned
// 32x32 multiplications, then use p=7*2^26+1 for the final low-word subtraction.
FC_AVX2 inline Vec multiply(Vec x, Vec w, Vec quotient) {
    Vec even = _mm256_mul_epu32(x,quotient);
    Vec odd = _mm256_mul_epu32(_mm256_srli_epi64(x,32),_mm256_srli_epi64(quotient,32));
    Vec q = _mm256_blend_epi32(_mm256_srli_epi64(even,32),odd,0xaa);
    Vec pq = add(q,_mm256_slli_epi32(sub(_mm256_slli_epi32(q,3),q),26));
    return sub(_mm256_mullo_epi32(x,w),pq);
}

template<bool Inverse> FC_AVX2 inline void butterfly(Vec& x, Vec& y, Vec w, Vec quotient) {
    Vec two_p = _mm256_set1_epi32(2*prime);
    if constexpr (Inverse) {
        Vec sum = reduce(add(x,y));
        y = multiply(sub(add(x,two_p),y),w,quotient);
        x = sum;
    } else {
        x=reduce(x);
        y=multiply(y,w,quotient);
        Vec sum=add(x,y);
        y=sub(add(x,two_p),y);
        x=sum;
    }
}

template<int Shuffle> FC_AVX2 inline Vec shuffle(Vec a, Vec b) {
    return _mm256_castps_si256(_mm256_shuffle_ps(_mm256_castsi256_ps(a),_mm256_castsi256_ps(b),Shuffle));
}

// At the three shortest stages, transpose two adjacent registers so each
// lane still holds one independent butterfly. The same lane ordering picks
// each butterfly's own twiddle. All three stages stay in registers.
template<int Half, bool Inverse>
FC_AVX2 inline void short_stage(Vec& a, Vec& b, const Root* roots) {
    Vec x,y,w,q;
    if constexpr (Half==1) {
        x=shuffle<0x88>(a,b);
        y=shuffle<0xdd>(a,b);
        Vec r=load(roots), s=load(roots+4);
        w=shuffle<0x88>(r,s);
        q=shuffle<0xdd>(r,s);
    } else if constexpr (Half==2) {
        x=_mm256_unpacklo_epi64(a,b);
        y=_mm256_unpackhi_epi64(a,b);
        Vec r=load(roots);
        w=_mm256_permutevar8x32_epi32(r,_mm256_setr_epi32(0,0,4,4,2,2,6,6));
        q=_mm256_permutevar8x32_epi32(r,_mm256_setr_epi32(1,1,5,5,3,3,7,7));
    } else {
        x=_mm256_permute2x128_si256(a,b,0x20);
        y=_mm256_permute2x128_si256(a,b,0x31);
        w=_mm256_set_m128i(_mm_set1_epi32(roots[1].value),_mm_set1_epi32(roots[0].value));
        q=_mm256_set_m128i(_mm_set1_epi32(roots[1].quotient),_mm_set1_epi32(roots[0].quotient));
    }
    butterfly<Inverse>(x,y,w,q);
    if constexpr (Half==1) {
        a=_mm256_unpacklo_epi32(x,y);
        b=_mm256_unpackhi_epi32(x,y);
    } else if constexpr (Half==2) {
        a=_mm256_unpacklo_epi64(x,y);
        b=_mm256_unpackhi_epi64(x,y);
    } else {
        a=_mm256_permute2x128_si256(x,y,0x20);
        b=_mm256_permute2x128_si256(x,y,0x31);
    }
}

template<bool Inverse>
FC_AVX2 inline void short_stages(std::uint32_t* data, std::size_t n, const Root* roots) {
    for (std::size_t i=0; i<n; i+=16) {
        Vec a=load(data+i), b=load(data+i+8);
        if constexpr (Inverse) {
            short_stage<1,true>(a,b,roots+i/2);
            short_stage<2,true>(a,b,roots+i/4);
            short_stage<4,true>(a,b,roots+i/8);
        } else {
            short_stage<4,false>(a,b,roots+i/8);
            short_stage<2,false>(a,b,roots+i/4);
            short_stage<1,false>(a,b,roots+i/2);
        }
        store(data+i,a); store(data+i+8,b);
    }
}

template<bool Inverse>
FC_AVX2 inline void transform(std::uint32_t* data, std::size_t n, const Plan& plan) {
    const Root* roots=(Inverse ? plan.inverse_roots : plan.roots).data();
    if constexpr (Inverse) short_stages<true>(data,n,roots);
    for (std::size_t half=Inverse ? 8 : n/2; half>=8 && half<n;
            half=Inverse ? 2*half : half/2) {
        for (std::size_t i=0, b=0; i<n; i+=2*half,++b) {
            Vec w=_mm256_set1_epi32(roots[b].value), q=_mm256_set1_epi32(roots[b].quotient);
            for (std::size_t j=i; j<i+half; j+=8) {
                Vec x=load(data+j), y=load(data+j+half);
                butterfly<Inverse>(x,y,w,q);
                store(data+j,x); store(data+j+half,y);
            }
        }
    }
    if constexpr (!Inverse) short_stages<false>(data,n,roots);
}
// For t=x*y < (4p)^2, q=floor(floor(t/2^30)*floor(2^60/p)/2^30)
// underestimates t/p by less than 1+2^30/p+(4p)^2/2^60 < 7. Thus the
// low-word difference stores the full remainder in [0,7p), even when q
// exceeds 32 bits. Two subtractions return a redundant residue in [0,2p).
FC_AVX2 inline Vec approximate_quotient(Vec t) {
    constexpr std::uint32_t reciprocal=(UINT64_C(1)<<60)/prime;
    return _mm256_srli_epi64(_mm256_mul_epu32(_mm256_srli_epi64(t,30),
                              _mm256_set1_epi32(reciprocal)),30);
}

FC_AVX2 inline Vec interleave_low(Vec even, Vec odd) {
    return _mm256_blend_epi32(even,_mm256_slli_epi64(odd,32),0xaa);
}

FC_AVX2 inline Vec product(Vec x, Vec y) {
    Vec even=_mm256_mul_epu32(x,y);
    Vec odd=_mm256_mul_epu32(_mm256_srli_epi64(x,32),_mm256_srli_epi64(y,32));
    Vec q=interleave_low(approximate_quotient(even),approximate_quotient(odd));
    Vec pq=add(q,_mm256_slli_epi32(sub(_mm256_slli_epi32(q,3),q),26));
    Vec r=sub(interleave_low(even,odd),pq);
    return reduce(_mm256_min_epu32(r,sub(r,_mm256_set1_epi32(4*prime))));
}

template<bool Weighted, bool Add>
FC_AVX2 inline void products(std::uint32_t* dst, const std::uint32_t* a, const std::uint32_t* b,
                             std::size_t n, Root weight) {
    Vec w=_mm256_set1_epi32(weight.value), q=_mm256_set1_epi32(weight.quotient);
    for (std::size_t i=0; i<n; i+=8) {
        Vec term=product(load(a+i),load(b+i));
        if constexpr (Weighted) term=multiply(term,w,q);
        if constexpr (Add) term=reduce(add(term,load(dst+i)));
        store(dst+i,term);
    }
}

FC_AVX2 inline void accumulate(std::uint32_t* dst, const std::uint32_t* a, const std::uint32_t* b,
                               std::size_t n, std::uint32_t weight, bool first) {
    const Root w=Plan::root(weight);
    if (weight==1) {
        if (first) products<false,false>(dst,a,b,n,w);
        else products<false,true>(dst,a,b,n,w);
    } else if (first) products<true,false>(dst,a,b,n,w);
    else products<true,true>(dst,a,b,n,w);
}
#undef FC_AVX2
} // namespace simd_ntt
} // namespace fc_contract
#endif
#endif
