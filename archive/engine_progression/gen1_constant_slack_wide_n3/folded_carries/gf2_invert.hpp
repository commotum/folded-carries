#ifndef FOLDED_CARRIES_GF2_INVERT_HPP
#define FOLDED_CARRIES_GF2_INVERT_HPP

#include <algorithm>
#include <cstddef>
#include <cstdint>

// C ABI implementation; include in one translation unit. Both buffers hold
// n rows of ceil(n / 64) words, low word first. Input is mutable scratch.
// With columns supplied as rows we reduce [A^T | I], so the resulting rows
// represent the columns of A^-1. Return 1 on success, 0 for a singular matrix.
extern "C" int gf2_invert_matrix(std::size_t n, std::uint64_t* matrix,
                                 std::uint64_t* inverse) noexcept {
    const std::size_t words = n / 64 + (n % 64 != 0);
    std::fill_n(inverse, n * words, std::uint64_t{0});
    for (std::size_t i = 0; i < n; ++i)
        inverse[i * words + i / 64] = std::uint64_t{1} << (i % 64);

    // Forward elimination. All words before the pivot word are already zero
    // in the remaining rows, but the right half may be dense in any word.
    for (std::size_t i = 0; i < n; ++i) {
        const std::size_t word = i / 64;
        const std::uint64_t mask = std::uint64_t{1} << (i % 64);
        std::size_t pivot = i;
        while (pivot < n && !(matrix[pivot * words + word] & mask)) ++pivot;
        if (pivot == n) return 0;
        auto* left = matrix + i * words;
        auto* right = inverse + i * words;
        if (pivot != i) {
            std::swap_ranges(left + word, left + words, matrix + pivot * words + word);
            std::swap_ranges(right, right + words, inverse + pivot * words);
        }
        for (std::size_t j = i + 1; j < n; ++j) {
            auto* target = matrix + j * words;
            if (!(target[word] & mask)) continue;
            for (std::size_t k = word; k < words; ++k) target[k] ^= left[k];
            auto* dest = inverse + j * words;
            for (std::size_t k = 0; k < words; ++k) dest[k] ^= right[k];
        }
    }

    // Clear pivots above the diagonal. At this point each pivot row on the
    // left reduces to e_i, so only the XORs on the right need to be stored.
    for (std::size_t i = n; i-- > 0;) {
        const std::size_t word = i / 64;
        const std::uint64_t mask = std::uint64_t{1} << (i % 64);
        const auto* right = inverse + i * words;
        for (std::size_t j = 0; j < i; ++j) {
            if (!(matrix[j * words + word] & mask)) continue;
            auto* dest = inverse + j * words;
            for (std::size_t k = 0; k < words; ++k) dest[k] ^= right[k];
        }
    }
    return 1;
}

#endif
