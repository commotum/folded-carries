#ifndef FOLDED_CARRIES_BINARY_FROBENIUS_HPP
#define FOLDED_CARRIES_BINARY_FROBENIUS_HPP

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <wmmintrin.h>
#define FC_FIELD_CLMUL 1
#endif

namespace fc_field {
using Word = std::uint64_t;

inline Word spread32(std::uint32_t v) {
    Word x = v;
    x = (x | (x << 16)) & UINT64_C(0x0000ffff0000ffff);
    x = (x | (x << 8)) & UINT64_C(0x00ff00ff00ff00ff);
    x = (x | (x << 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    x = (x | (x << 2)) & UINT64_C(0x3333333333333333);
    return (x | (x << 1)) & UINT64_C(0x5555555555555555);
}

inline void square_words(const Word* src, Word* dst, size_t words) {
    for (size_t j = 0; j < words; ++j) {
        dst[2*j] = spread32(static_cast<std::uint32_t>(src[j]));
        dst[2*j+1] = spread32(static_cast<std::uint32_t>(src[j] >> 32));
    }
}
#ifdef FC_FIELD_CLMUL
__attribute__((target("pclmul,sse2")))
inline void square_clmul(const Word* src, Word* dst, size_t words) {
    for (size_t j = 0; j < words; ++j) {
        const __m128i a = _mm_set_epi64x(0,static_cast<long long>(src[j]));
        _mm_storeu_si128(reinterpret_cast<__m128i*>(dst+2*j),_mm_clmulepi64_si128(a,a,0));
    }
}
#endif

// Packed binary Frobenius for sparse moduli. Fold whole blocks of high bits
// whose images cannot reach the source block, then advance toward degree n.
inline int frobenius(size_t n, const int* lower, size_t count, Word* value, size_t times) {
    if (!n || !value || !lower || !count || count > n) return -1;
    int top = -1;
    for (size_t j = 0; j < count; ++j) {
        if (lower[j] <= top || size_t(lower[j]) >= n) return -1;
        top = lower[j];
    }
    const size_t words = (n+63)/64;
    const Word mask = n%64 ? (Word(1) << (n%64))-1 : ~Word(0);
    const size_t block = (n-size_t(top))/64;
    std::vector<Word> scratch(2*words+2), high(words+1);
    auto square = square_words;
#ifdef FC_FIELD_CLMUL
    if (__builtin_cpu_supports("pclmul")) square = square_clmul;
#endif
    value[words-1] &= mask;
    while (times--) {
        square(value,scratch.data(),words);
        if (block) {
            size_t end = (n+62)/64; // ceil((n-1)/64) high words in a square
            while (end) {
                const size_t first = end > block ? end-block : 0;
                for (size_t j = first; j < end; ++j) {
                    const size_t i = n/64+j;
                    high[j] = scratch[i] >> (n%64);
                    if (n%64) high[j] |= scratch[i+1] << (64-n%64);
                }
                for (size_t k = 0; k < count; ++k) {
                    const size_t off = size_t(lower[k])/64, s = size_t(lower[k])%64;
                    if (!s) {
                        for (size_t j = first; j < end; ++j) scratch[j+off] ^= high[j];
                    } else {
                        for (size_t j = first; j < end; ++j) scratch[j+off] ^= high[j] << s;
                        for (size_t j = first; j < end; ++j) scratch[j+off+1] ^= high[j] >> (64-s);
                    }
                }
                end = first;
            }
        } else {
            // A high tap lies less than a word below the leading term.
            for (size_t i = 2*n-1; i-- > n;) {
                if (!(scratch[i/64] & (Word(1) << (i%64)))) continue;
                for (size_t k = 0; k < count; ++k) {
                    const size_t bit = i-n+size_t(lower[k]);
                    scratch[bit/64] ^= Word(1) << (bit%64);
                }
            }
        }
        std::copy_n(scratch.data(),words,value);
        value[words-1] &= mask;
    }
    return 0;
}
} // namespace fc_field

#undef FC_FIELD_CLMUL
#endif
