#ifndef WELCH_DOUBLING_KERNELS_HPP
#define WELCH_DOUBLING_KERNELS_HPP

#include "buffer_allocator.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <map>
#include <mutex>
#include <stdexcept>
#include <utility>
#include <vector>

#if defined(__PCLMUL__) || defined(__AVX2__)
#include <immintrin.h>
#endif

namespace wd {
using Coeff = std::vector<std::uint8_t, BufferAllocator<std::uint8_t>>;
using Spectrum = std::vector<std::uint32_t, BufferAllocator<std::uint32_t>>;
using Packed = std::vector<std::uint64_t, BufferAllocator<std::uint64_t>>;
static_assert(sizeof(std::size_t) >= 8, "Welch spectra require 64-bit size_t");

// Weights in a canonical row count as repeated products for reconstruction.
class ProductBatch {
    std::size_t used_ = 0, cap_;
public:
    explicit ProductBatch(std::size_t cap) : cap_(cap) {
        if (!cap) throw std::invalid_argument("empty NTT batch");
    }
    template<class Mac, class Flush> void add(Mac mac, Flush flush) {
        mac(used_ == 0);
        if (++used_ == cap_) finish(flush);
    }
    template<class Flush> void finish(Flush flush) {
        if (used_) {
            flush();
            used_ = 0;
        }
    }
};

namespace kernel_detail {
using U32 = std::uint32_t;
using U64 = std::uint64_t;
constexpr U32 prime = 3221225473U;
constexpr U32 radix_residue = 1073741823U; // 2^32 mod q

// Unsigned subtraction preserves the low three bits of the signed integer,
// including on implementations that do not use a signed two's complement cast.
inline U32 coefficient_bits(U32 value, unsigned mask) {
    if (mask == 7 && value > prime/2) value -= prime;
    return value & mask;
}

inline U32 power(U32 base, U32 exponent) {
    U64 result=1, factor=base;
    while (exponent) {
        if (exponent & 1) result = result * factor % prime;
        factor = factor * factor % prime;
        exponent >>= 1;
    }
    return static_cast<U32>(result);
}
inline U32 add(U32 a, U32 b) { return a >= prime-b ? a-(prime-b) : a+b; }
inline U32 sub(U32 a, U32 b) { return a < b ? a+(prime-b) : a-b; }

// REDC by subtraction. The ordinary product, and m*q, both fit unsigned
// 64 bits. Their low words agree because q^{-1}=1+2^30 mod 2^32.
inline U32 mont(U32 a, U32 b) {
    const U64 product=U64(a)*b;
    const U32 low=U32(product), m=low+(low<<30);
    return sub(U32(product>>32),U32((U64(m)*prime)>>32));
}
#if defined(__AVX2__)
using Vec = __m256i;
inline Vec load(const U32* p) { return _mm256_loadu_si256(reinterpret_cast<const Vec*>(p)); }
inline void store(U32* p, Vec x) { _mm256_storeu_si256(reinterpret_cast<Vec*>(p),x); }
inline Vec splat(U32 x) { return _mm256_set1_epi32(static_cast<int>(x)); }
inline Vec less(Vec a, Vec b) {
    const Vec high = splat(0x80000000U);
    return _mm256_cmpgt_epi32(_mm256_xor_si256(b,high),_mm256_xor_si256(a,high));
}
inline Vec vsub(Vec a,Vec b) {
    const Vec d=_mm256_sub_epi32(a,b);
    return _mm256_add_epi32(d,_mm256_and_si256(less(a,b),splat(prime)));
}
inline Vec vadd(Vec a,Vec b) {
    return vsub(a,_mm256_sub_epi32(splat(prime),b));
}
inline Vec vmont(Vec a,Vec b) {
    const Vec even=_mm256_mul_epu32(a,b);
    const Vec odd=_mm256_mul_epu32(_mm256_srli_epi64(a,32),_mm256_srli_epi64(b,32));
    const Vec lo=_mm256_blend_epi32(even,_mm256_slli_epi64(odd,32),0xaa);
    const Vec hi=_mm256_blend_epi32(_mm256_srli_epi64(even,32),odd,0xaa);
    const Vec m=_mm256_add_epi32(lo,_mm256_slli_epi32(lo,30));
    // floor(m*q / 2^32) = m - floor(m/4) - carry, where the
    // carry is the overflow when forming lo + (lo << 30).
    const Vec mh=_mm256_add_epi32(_mm256_sub_epi32(m,_mm256_srli_epi32(m,2)),less(m,lo));
    return vsub(hi,mh);
}

template<bool inverse> inline void bf(Vec& x,Vec& y,Vec w) {
    if constexpr (inverse) {
        Vec t=x;
        x=vadd(t,y);
        y=vmont(vsub(t,y),w);
    } else {
        Vec t=vmont(y,w);
        y=vsub(x,t);
        x=vadd(x,t);
    }
}
template<int imm> inline Vec shuffle(Vec x,Vec y) {
    return _mm256_castps_si256(_mm256_shuffle_ps(_mm256_castsi256_ps(x),_mm256_castsi256_ps(y),imm));
}
// Process the final three forward or first three inverse stages in registers.
// Each half-stage broadcasts the root belonging to its own butterfly group.
template<int half, bool inverse>
inline void short_stage(Vec& a,Vec& b,const U32* r) {
    Vec x,y,w;
    if constexpr(half==4) {
        x=_mm256_permute2x128_si256(a,b,0x20);
        y=_mm256_permute2x128_si256(a,b,0x31);
        w=_mm256_set_m128i(_mm_set1_epi32(r[1]),_mm_set1_epi32(r[0]));
    } else if constexpr(half==2) {
        x=_mm256_unpacklo_epi64(a,b);
        y=_mm256_unpackhi_epi64(a,b);
        w=_mm256_setr_epi32(r[0],r[0],r[2],r[2],r[1],r[1],r[3],r[3]);
    } else {
        x=shuffle<0x88>(a,b);
        y=shuffle<0xdd>(a,b);
        w=_mm256_permutevar8x32_epi32(load(r),_mm256_setr_epi32(0,1,4,5,2,3,6,7));
    }
    bf<inverse>(x,y,w);
    if constexpr(half==4) {
        a=_mm256_permute2x128_si256(x,y,0x20);
        b=_mm256_permute2x128_si256(x,y,0x31);
    } else if constexpr(half==2) {
        a=_mm256_unpacklo_epi64(x,y);
        b=_mm256_unpackhi_epi64(x,y);
    } else {
        a=_mm256_unpacklo_epi32(x,y);
        b=_mm256_unpackhi_epi32(x,y);
    }
}
#endif

template<bool inverse> inline void block_stage(U32* data,std::size_t half,U32 w) {
    std::size_t j=0;
#if defined(__AVX2__)
    for (;j+8<=half;j+=8) {
        Vec x=load(data+j),y=load(data+j+half);
        bf<inverse>(x,y,splat(w));
        store(data+j,x);
        store(data+j+half,y);
    }
#endif
    for (;j<half;++j) {
        U32 x=data[j], y=data[j+half];
        if constexpr(inverse) {
            data[j]=add(x,y);
            data[j+half]=mont(sub(x,y),w);
        } else {
            y=mont(w,y);
            data[j]=add(x,y);
            data[j+half]=sub(x,y);
        }
    }
}

// Recurse only outside the cache-sized tile. Within a tile the stages
// sweep contiguous memory. Block indices refer to the global transform.
template<bool inverse>
inline void transform(U32* data,std::size_t length,std::size_t offset,const U32* roots) {
    if (length>4096) {
        const auto half=length/2;
        if constexpr (!inverse) block_stage<false>(data,half,roots[offset/length]);
        transform<inverse>(data,half,offset,roots);
        transform<inverse>(data+half,half,offset+half,roots);
        if constexpr (inverse) block_stage<true>(data,half,roots[offset/length]);
        return;
    }
    auto stage=[&](std::size_t half) {
        for (std::size_t j=0;j<length;j+=2*half)
            block_stage<inverse>(data+j,half,roots[(offset+j)/(2*half)]);
    };
    std::size_t first=1;
#if defined(__AVX2__)
    if (length>=16) first=8;
    auto shorts=[&]() {
        for (std::size_t i=0;i<length;i+=16) {
            Vec a=load(data+i),b=load(data+i+8);
            if constexpr(inverse) {
                short_stage<1,true>(a,b,roots+(offset+i)/2);
                short_stage<2,true>(a,b,roots+(offset+i)/4);
                short_stage<4,true>(a,b,roots+(offset+i)/8);
            } else {
                short_stage<4,false>(a,b,roots+(offset+i)/8);
                short_stage<2,false>(a,b,roots+(offset+i)/4);
                short_stage<1,false>(a,b,roots+(offset+i)/2);
            }
            store(data+i,a); store(data+i+8,b);
        }
    };
    if constexpr(inverse) if (first==8) shorts();
#endif
    if constexpr(inverse) {
        for (std::size_t h=first;h<length;h*=2) stage(h);
    } else {
        for (std::size_t h=length/2;h>=first;h/=2) stage(h);
    }
#if defined(__AVX2__)
    if constexpr(!inverse) if (first==8) shorts();
#endif
}
} // namespace kernel_detail

class NttPlan {
    using U32=std::uint32_t;
    const std::size_t p_;
    std::size_t length_=1;
    mutable Spectrum roots_,inverse_roots_;
    mutable std::once_flag roots_once_;
    void prepare_roots() const {
        using namespace kernel_detail;
        std::call_once(roots_once_,[&] {
            roots_.resize(std::max<std::size_t>(1,length_/2));
            inverse_roots_.resize(roots_.size());
            roots_[0]=inverse_roots_[0]=radix_residue;
            for (std::size_t k=1;k<roots_.size();k*=2) {
                const auto root=power(5,(prime-1)/(4*k)), inv=power(root,prime-2);
                for (std::size_t i=0;i<k;++i) {
                    roots_[k+i]=U32(std::uint64_t(roots_[i])*root%prime);
                    inverse_roots_[k+i]=U32(std::uint64_t(inverse_roots_[i])*inv%prime);
                }
            }
        });
    }
    U32 inverse_scale_, digits_[256];
    mutable std::once_flag phases_once_;
    mutable Spectrum phase_,fold_left_,fold_right_;

    // j=bitreverse(k) over M=N/2 bins. The partner for M-k reflects
    // within j's dyadic block [r,2r). Each pair can be processed in place.
    void prepare_phases() const {
        using namespace kernel_detail;
        if ((p_ & 1)==0 || p_<3) throw std::invalid_argument("symmetric NTT requires odd p >= 3");
        prepare_roots();
        std::call_once(phases_once_,[&] {
            const std::size_t m=length_/2;
            phase_.resize(m); fold_left_.resize(m); fold_right_.resize(m);
            phase_[0]=radix_residue;
            for (std::size_t r=1;r<m;r*=2) {
                auto u=power(power(5,(prime-1)/(4*r)),static_cast<U32>(p_));
                for (std::size_t i=0;i<r;++i)
                    phase_[r+i]=U32(std::uint64_t(phase_[i])*u%prime);
            }
            fold_left_[0]=add(radix_residue,radix_residue);
            fold_right_[0]=0;
            for (std::size_t r=1;r<m;r*=2) {
                for (std::size_t j=r;j<2*r;++j) {
                    const auto u=phase_[j];
                    // u(j') = -u(j)^{-1} since p is odd.
                    fold_left_[j]=sub(radix_residue,phase_[3*r-1-j]);
                    fold_right_[j]=sub(mont(u,u),u);
                }
            }
        });
    }

    // For the forward phase, combine x[j] + phase[j]*x[partner].
    // The inverse uses both precomputed multipliers for cyclic folding.
    template<bool inverse> void combine(Spectrum& x) const {
        using namespace kernel_detail;
        x[0]=add(x[0],x[0]);
        for (std::size_t r=1;r<x.size();r*=2) {
            std::size_t lo=r, end=2*r;
#if defined(__AVX2__)
            const Vec reverse=_mm256_setr_epi32(7,6,5,4,3,2,1,0);
            for (;end-lo>=16;lo+=8,end-=8) {
                Vec a=load(x.data()+lo), b=load(x.data()+end-8);
                Vec rev_a=_mm256_permutevar8x32_epi32(a,reverse);
                Vec rev_b=_mm256_permutevar8x32_epi32(b,reverse);
                if constexpr(inverse) {
                    a=vadd(vmont(a,load(fold_left_.data()+lo)),vmont(rev_b,load(fold_right_.data()+lo)));
                    b=vadd(vmont(b,load(fold_left_.data()+end-8)),vmont(rev_a,load(fold_right_.data()+end-8)));
                } else {
                    a=vadd(a,vmont(rev_b,load(phase_.data()+lo)));
                    b=vadd(b,vmont(rev_a,load(phase_.data()+end-8)));
                }
                store(x.data()+lo,a); store(x.data()+end-8,b);
            }
#endif
            while (lo<end) {
                const auto hi=--end;
                const U32 a=x[lo], b=x[hi];
                if constexpr(inverse) {
                    x[lo]=add(mont(a,fold_left_[lo]),mont(b,fold_right_[lo]));
                    x[hi]=add(mont(b,fold_left_[hi]),mont(a,fold_right_[hi]));
                } else {
                    x[lo]=add(a,mont(b,phase_[lo]));
                    x[hi]=add(b,mont(a,phase_[hi]));
                }
                ++lo;
            }
        }
    }
public:
    mutable std::atomic<std::uint64_t> calls_forward{0},calls_inverse{0};
    explicit NttPlan(std::size_t p):p_(p) {
        using namespace kernel_detail;
        if (!p || p>(std::size_t(1)<<29)) throw std::invalid_argument("unsupported NTT ring length");
        while (length_<2*p-1) length_*=2;
        inverse_scale_=power(U32(length_),prime-2);
        for (unsigned i=0;i<256;++i) {
            const unsigned residue = i & 7;
            const U32 centered = residue < 4 ? residue : prime - (8 - residue);
            digits_[i] = U32(std::uint64_t(centered)*radix_residue%prime);
        }
    }
    std::size_t size() const {return length_;}
    std::size_t max_terms(unsigned mask) const {
        if (mask!=1 && mask!=7) throw std::invalid_argument("invalid coefficient mask");
        // Binary inputs are nonnegative. A centered mod-8 product has
        // |coefficient| <= 16*p_, so both halves of the field are needed.
        const auto capacity = std::uint64_t(kernel_detail::prime-1);
        const auto count = capacity / ((mask == 1 ? 1ULL : 32ULL) * p_);
        if (!count) throw std::length_error("one cyclic product exceeds the reconstruction prime");
        return count;
    }
    void forward(const Coeff& input,Spectrum& out) const {
        if (input.size()!=p_) throw std::invalid_argument("incorrect NTT input extent");
        prepare_roots();
        out.resize(length_);
        for (std::size_t i=0;i<p_;++i) out[i]=digits_[input[i]];
        std::fill(out.begin()+p_,out.end(),0);
        kernel_detail::transform<false>(out.data(),length_,0,roots_.data());
        calls_forward.fetch_add(1,std::memory_order_relaxed);
    }
    // For origin-zero H-invariant cyclic representatives P, the full
    // padded polynomial obeys P(z)=E(z^2)+z^p E(z^-2), E_i=P_{2i}.
    // Only k=0..N/2-1 need be stored: P(-1)=0 and P(z^-1)=z^-p P(z).
    void symmetric_forward(const Coeff& input,Spectrum& out) const {
        if (input.size()!=p_ || input[0]) throw std::invalid_argument("incorrect symmetric NTT input");
        symmetric_forward_from([&](std::size_t k) { return input[k]; },out);
    }
    // Values are ordinary mod-8 residues in an origin-zero, symmetric
    // representative. The accessor also permits direct compact-to-NTT expansion.
    template<class Get> void symmetric_forward_from(Get get,Spectrum& out) const {
        prepare_phases();
        const auto m=length_/2, used=(p_+1)/2;
        out.resize(m);
        out[0]=0;
        for (std::size_t i=1;i<used;++i) out[i]=digits_[get(2*i)];
        std::fill(out.begin()+used,out.end(),0);
        kernel_detail::transform<false>(out.data(),m,0,roots_.data());
        combine<false>(out);
        calls_forward.fetch_add(1,std::memory_order_relaxed);
    }

private:
    static void mac_extent(std::size_t len,Spectrum& dst,const Spectrum& a,const Spectrum& b,bool first) {
        using namespace kernel_detail;
        if (a.size()!=len || b.size()!=len || (!first && dst.size()!=len))
            throw std::invalid_argument("incorrect spectrum extent");
        if (first) dst.resize(len);
        std::size_t i=0;
#if defined(__AVX2__)
        for (;i+8<=len;i+=8) {
            Vec v=vmont(load(a.data()+i),load(b.data()+i));
            if (!first) v=vadd(v,load(dst.data()+i));
            store(dst.data()+i,v);
        }
#endif
        for (;i<len;++i) {
            U32 v=mont(a[i],b[i]);
            dst[i]=first ? v : add(dst[i],v);
        }
    }
public:
    void mac(Spectrum& dst,const Spectrum& a,const Spectrum& b,bool first) const {
        mac_extent(length_,dst,a,b,first);
    }
    void symmetric_mac(Spectrum& dst,const Spectrum& a,const Spectrum& b,bool first) const {
        mac_extent(length_/2,dst,a,b,first);
    }

    // H is a sum of products of origin-zero symmetric representatives.
    // T(z)=(1+z^{-p})H(z) has cyclic coefficients in its first p slots.
    // Its even decimation has 2*DFT(T_even)[k] = (1+u^{-1}) H[k]
    // + (u^2-u) H[M-k], u=omega^{pk}. The inverse of length M=N/2
    // thus takes scaling 1/N. Every +/- pair has precisely one even index.
    void symmetric_inverse_add(Spectrum& work,Coeff& dst,unsigned mask) const {
        using namespace kernel_detail;
        const auto m=length_/2, used=(p_+1)/2;
        if (work.size()!=m) throw std::invalid_argument("incorrect symmetric inverse extent");
        (void)max_terms(mask);
        if (dst.empty()) dst.resize(p_);
        if (dst.size()!=p_) throw std::invalid_argument("incorrect symmetric cyclic extent");
        prepare_phases();
        combine<true>(work);
        transform<true>(work.data(),m,0,inverse_roots_.data());
        std::size_t i=0;
#if defined(__AVX2__)
        for (;i+8<=used;i+=8) store(work.data()+i,vmont(load(work.data()+i),splat(inverse_scale_)));
#endif
        for (;i<used;++i) work[i]=mont(work[i],inverse_scale_);
        calls_inverse.fetch_add(1,std::memory_order_relaxed);
        dst[0]=(dst[0]+coefficient_bits(work[0],mask))&mask;
        for (i=1;i<used;++i) {
            const auto v=coefficient_bits(work[i],mask);
            dst[2*i]=(dst[2*i]+v)&mask;
            dst[p_-2*i]=(dst[p_-2*i]+v)&mask;
        }
    }
    // Fold the two linear pieces in the field before signed decoding.
    void inverse_add(Spectrum& spectrum,Coeff& dst,unsigned mask) const {
        using namespace kernel_detail;
        if (spectrum.size()!=length_) throw std::invalid_argument("incorrect inverse extent");
        (void)max_terms(mask);
        if (dst.empty()) dst.resize(p_);
        if (dst.size()!=p_) throw std::invalid_argument("incorrect cyclic destination extent");
        prepare_roots();
        transform<true>(spectrum.data(),length_,0,inverse_roots_.data());
        std::size_t i=0;
#if defined(__AVX2__)
        for (;i+8<=2*p_-1;i+=8)
            store(spectrum.data()+i,vmont(load(spectrum.data()+i),splat(inverse_scale_)));
#endif
        for (;i<2*p_-1;++i) spectrum[i]=mont(spectrum[i],inverse_scale_);
        for (i=0;i+1<p_;++i)
            dst[i]=(dst[i]+coefficient_bits(add(spectrum[i],spectrum[i+p_]),mask))&mask;
        dst[i]=(dst[i]+coefficient_bits(spectrum[i],mask))&mask;
        calls_inverse.fetch_add(1,std::memory_order_relaxed);
    }
};

inline void pack(const Coeff& a,Packed& packed) {
    packed.resize((a.size()+63)/64);
    std::size_t w=0;
#if defined(__AVX2__)
    for (;w<a.size()/64;++w) {
        const auto* x=reinterpret_cast<const __m256i*>(a.data()+64*w);
        const auto lo=_mm256_slli_epi64(_mm256_loadu_si256(x),7);
        const auto hi=_mm256_slli_epi64(_mm256_loadu_si256(x+1),7);
        packed[w]=std::uint32_t(_mm256_movemask_epi8(lo)) |
                  (std::uint64_t(std::uint32_t(_mm256_movemask_epi8(hi)))<<32);
    }
#endif
    for (;w<packed.size();++w) {
        std::uint64_t v=0;
        for (std::size_t j=0;j<std::min<std::size_t>(64,a.size()-64*w);++j)
            v|=std::uint64_t(a[64*w+j]&1)<<j;
        packed[w]=v;
    }
}
inline void unpack(const Packed& a,std::size_t p,Coeff& out) {
    if (a.size()!=(p+63)/64) throw std::invalid_argument("incorrect packed extent");
    out.resize(p);
    std::size_t i=0;
#if defined(__AVX2__)
    const auto sel=_mm256_setr_epi32(0,0,0x01010101,0x01010101,0x02020202,0x02020202,0x03030303,0x03030303);
    const auto bits=_mm256_set1_epi64x(static_cast<long long>(UINT64_C(0x8040201008040201)));
    for (;i+32<=p;i+=32) {
        const auto word=static_cast<unsigned>(a[i/64]>>(i%64));
        const auto bytes=_mm256_shuffle_epi8(_mm256_set1_epi32(static_cast<int>(word)),sel);
        const auto is_zero=_mm256_cmpeq_epi8(_mm256_and_si256(bytes,bits),_mm256_setzero_si256());
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(out.data()+i),
                            _mm256_andnot_si256(is_zero,_mm256_set1_epi8(1)));
    }
#endif
    for (;i<p;++i) out[i]=(a[i/64]>>(i%64))&1;
}

namespace kernel_detail {
inline constexpr std::size_t leaf_words=8;
template<unsigned length>
inline void base_product(U64* out,const U64* a,const U64* b) {
    std::fill_n(out,2*length,U64(0));
#if defined(__PCLMUL__)
    for (unsigned i=0;i<length;++i) {
        const auto x=_mm_cvtsi64_si128(static_cast<long long>(a[i]));
        __m128i carry=_mm_setzero_si128();
        for (unsigned j=0;j<length;++j) {
            const auto y=_mm_cvtsi64_si128(static_cast<long long>(b[j]));
            const auto prod=_mm_clmulepi64_si128(x,y,0);
            out[i+j]^=U64(_mm_cvtsi128_si64(_mm_xor_si128(carry,prod)));
            carry=_mm_srli_si128(prod,8);
        }
        out[i+length]^=U64(_mm_cvtsi128_si64(carry));
    }
#else
    for (unsigned i=0;i<length;++i) {
        for (unsigned j=0;j<length;++j) {
            U64 x=a[i], y=b[j], lo=0,hi=0;
            while (x) {
                unsigned bit=0;
                for (U64 v=x; !(v&1);v>>=1) ++bit;
                lo^=y<<bit;
                if (bit) hi^=y>>(64-bit);
                x&=x-1;
            }
            out[i+j]^=lo; out[i+j+1]^=hi;
        }
    }
#endif
}
inline void karatsuba(U64* out,const U64* a,const U64* b,std::size_t n,U64* tmp) {
    switch(n) {
        case 1: return base_product<1>(out,a,b);
        case 2: return base_product<2>(out,a,b);
        case 3: return base_product<3>(out,a,b);
        case 4: return base_product<4>(out,a,b);
        case 5: return base_product<5>(out,a,b);
        case 6: return base_product<6>(out,a,b);
        case 7: return base_product<7>(out,a,b);
        case 8: return base_product<8>(out,a,b);
    }
    const std::size_t h=(n+1)/2, t=n-h;
    karatsuba(out,a,b,h,tmp);
    karatsuba(out+2*h,a+h,b+h,t,tmp);
    U64* sa=tmp; U64* sb=sa+h; U64* cross=sb+h;
    for (std::size_t i=0;i<t;++i) {sa[i]=a[i]^a[h+i]; sb[i]=b[i]^b[h+i];}
    if (h!=t) {sa[t]=a[t]; sb[t]=b[t];}
    karatsuba(cross,sa,sb,h,cross+2*h);
    for (std::size_t i=0;i<2*h;++i) cross[i]^=out[i];
    for (std::size_t i=0;i<2*t;++i) cross[i]^=out[2*h+i];
    for (std::size_t i=0;i<n;++i) out[h+i]^=cross[i];
}
} // namespace kernel_detail

inline void packed_mac(Packed& dst,const Packed& a,const Packed& b,std::size_t p,Packed& scratch) {
    const std::size_t n=(p+63)/64;
    if (!n || a.size()!=n || b.size()!=n || (!dst.empty() && dst.size()!=n))
        throw std::invalid_argument("incorrect packed product extent");
    std::size_t need=2*n+1;
    for (std::size_t m=n;m>kernel_detail::leaf_words;) {m=(m+1)/2;need+=4*m;}
    scratch.resize(need);
    kernel_detail::karatsuba(scratch.data(),a.data(),b.data(),n,scratch.data()+2*n+1);
    scratch[2*n]=0;
    if (dst.empty()) dst.resize(n);
    const unsigned shift=p%64;
    for (std::size_t i=0;i<n;++i) {
        std::uint64_t high=scratch[i+p/64]>>shift;
        if (shift) high|=scratch[i+p/64+1]<<(64-shift);
        dst[i]^=scratch[i]^high;
    }
    if (shift) dst.back()&=(UINT64_C(1)<<shift)-1;
}

struct KernelCosts {double packed,forward,inverse,mac;};
inline KernelCosts support_costs(const NttPlan& plan,std::size_t p,bool symmetric=true) {
    using Clock=std::chrono::steady_clock;
    static std::mutex lock;
    static std::map<std::pair<std::size_t,bool>,KernelCosts> cache;
    std::lock_guard<std::mutex> guard(lock);
    const auto key=std::make_pair(p,symmetric);
    const auto found=cache.find(key);
    if (found!=cache.end()) return found->second;
    Coeff a(p), b(p), out;
    std::uint64_t seed=1;
    for (std::size_t i=0;i<p;++i) {
        seed=seed*UINT64_C(6364136223846793005)+1;
        a[i]=(seed>>63)&1; b[i]=(seed>>59)&1;
    }
    if (symmetric) {
        a[0]=b[0]=0;
        for (std::size_t i=1;i<=p/2;++i) { a[p-i]=a[i]; b[p-i]=b[i]; }
    }
    auto forward=symmetric ? &NttPlan::symmetric_forward : &NttPlan::forward;
    auto mac=symmetric ? &NttPlan::symmetric_mac : &NttPlan::mac;
    auto inverse=symmetric ? &NttPlan::symmetric_inverse_add : &NttPlan::inverse_add;
    Packed pa,pb,dst,tmp;
    pack(a,pa); pack(b,pb);
    Spectrum fa,fb,sum;
    (plan.*forward)(a,fa); (plan.*forward)(b,fb);
    (plan.*mac)(sum,fa,fb,true);
    const std::size_t repeats=p<5000 ? 8 : (p<300000 ? 3 : 1);
    auto measure=[&](auto operation) {
        auto start=Clock::now();
        for (std::size_t i=0;i<repeats;++i) operation();
        return std::chrono::duration<double>(Clock::now()-start).count()/repeats;
    };
    KernelCosts costs;
    costs.packed=measure([&]{packed_mac(dst,pa,pb,p,tmp);});
    costs.forward=measure([&]{(plan.*forward)(a,fa);});
    costs.mac=measure([&]{(plan.*mac)(sum,fa,fb,false);});
    // Each inverse is correct as a transform on any field spectrum. Reuse
    // the modified vector to measure just the actual inverse/fold operation.
    costs.inverse=measure([&]{(plan.*inverse)(sum,out,1);});
    cache.emplace(key,costs);
    return costs;
}
} // namespace wd
#endif
