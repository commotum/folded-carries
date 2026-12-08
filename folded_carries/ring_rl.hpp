#ifndef FOLDED_CARRIES_RING_RL_HPP
#define FOLDED_CARRIES_RING_RL_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <mutex>
#include <stdexcept>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#include "karatsuba_wide.hpp"

namespace fc_ring {

namespace detail {
using limb = std::uint64_t;

inline std::size_t positive(std::size_t value) {
    if (!value) throw std::invalid_argument("RingRL requires positive degree and precision");
    return value;
}

inline std::size_t checked_product(std::size_t a, std::size_t b) {
    if (b && a > std::numeric_limits<std::size_t>::max() / b)
        throw std::length_error("ring buffer size overflow");
    return a * b;
}

inline std::size_t full_product_words(std::size_t n, std::size_t W) {
    // A vector's pointer difference and byte offset must both be representable.
    const auto max_words = std::vector<limb>().max_size();
    if (n > (max_words / W + 1) / 2)
        throw std::length_error("ring product exceeds addressable limb storage");
    return (n + (n-1)) * W;
}

inline limb add_word(limb a, limb b, limb& carry) {
    const limb s = a + b, t = s + carry;
    carry = (s < a) | (t < s);
    return t;
}

inline limb sub_word(limb a, limb b, limb& borrow) {
    const limb s = a - b, t = s - borrow;
    borrow = (a < b) | (s < borrow);
    return t;
}

#if defined(__SIZEOF_INT128__)
__extension__ typedef unsigned __int128 wide;
inline wide load_wide(const limb* p) {
    return (wide(p[1]) << 64) | p[0];
}
#endif

// Return the low word of a*b + c + carry and replace carry by the high word.
// Its maximum is (2^64-1)^2 + 2*(2^64-1) = 2^128-1.
inline limb mac_word(limb a, limb b, limb c, limb& carry) {
#if defined(__SIZEOF_INT128__)
    const wide v = wide(a) * b + c + carry;
    carry = limb(v >> 64);
    return limb(v);
#else
    const limb al = std::uint32_t(a), ah = a >> 32;
    const limb bl = std::uint32_t(b), bh = b >> 32;
    const limb p = al * bl, t = ah * bl + (p >> 32);
    const limb u = al * bh + std::uint32_t(t);
    const limb lo = (u << 32) | std::uint32_t(p);
    const limb hi = ah * bh + (t >> 32) + (u >> 32);
    const limb s = lo + c, v = s + carry;
    carry = hi + (s < lo) + (v < s);
    return v;
#endif
}

inline void coefficient_mac(limb* dst, const limb* a, const limb* b, std::size_t W) {
    for (std::size_t j = 0; j < W; ++j) {
        limb carry = 0;
        for (std::size_t k = 0; k < W - j; ++k)
            dst[j+k] = mac_word(a[j], b[k], dst[j+k], carry);
    }
}
} // namespace detail

// Exact mixed-radix Kronecker convolution. All arrays in this detail layer
// hold either unnormalised NTT residues or canonical little-endian limbs.
namespace detail {

struct NttRoot {
    std::uint32_t value;
    std::uint32_t quotient;  // floor(value * 2^32 / P), for Shoup multiplication
};

template<std::uint32_t P>
struct NttPrime {
    using u32 = std::uint32_t;
    using u64 = std::uint64_t;
    std::vector<NttRoot> roots, inverse_roots;
    u32 inverse_length = 1;

    static constexpr u32 power(u32 x, u32 e) {
        u32 r = 1;
        while (e) {
            if (e & 1) r = u32(u64(r) * x % P);
            x = u32(u64(x) * x % P);
            e >>= 1;
        }
        return r;
    }

    static constexpr NttRoot root(u32 x) {
        return {x, u32((u64(x) << 32) / P)};
    }

    void prepare(std::size_t largest_axis, std::size_t length) {
        inverse_length = power(u32(length % P), P - 2);
        if (largest_axis == 1) return;
        roots.resize(largest_axis / 2);
        inverse_roots.resize(largest_axis / 2);
        roots[0] = inverse_roots[0] = root(1);
        // The first 2^k entries are powers of a primitive 2^(k+1)-th
        // root, in k-bit reversed exponent order. Every axis uses a prefix.
        for (std::size_t m = 1; m < roots.size(); m *= 2) {
            constexpr u32 generator = P == 2013265921 ? 31 : 3;
            u32 w = power(generator, u32((P - 1) / (4 * m)));
            u32 iw = power(w, P - 2);
            for (std::size_t j = 0; j < m; ++j) {
                roots[m + j] = root(u32(u64(roots[j].value) * w % P));
                inverse_roots[m + j] = root(u32(u64(inverse_roots[j].value) * iw % P));
            }
        }
    }

    // Small primes can carry redundant residues in [0,2P). For the large
    // prime keep canonical residues, so sums always fit in a 32-bit word.
    static constexpr u32 range = P < (u32(1) << 30) ? 2 * P : P;
    static u32 reduce(u32 x) { return x >= range ? x - range : x; }

    static u32 multiply_root(u32 x, NttRoot w) {
        // floor(x*w/P) differs from this estimate by at most 1 for x<2^32.
        // The difference of the low words is the residue in [0,2P).
        u32 q = u32((u64(x) * w.quotient) >> 32);
        u32 r = x * w.value - q * P;
        if constexpr (range == P) return reduce(r);
        else return r;
    }

    template<bool Inverse>
    void axis(u32* data, std::size_t length, std::size_t axis_length,
              std::size_t pitch) const {
        // A butterfly spans "pitch" adjacent independent transforms. DIF
        // forward and DIT inverse agree on bit-reversed spectral order.
        std::size_t blocks = Inverse ? axis_length / 2 : 1;
        while (blocks && blocks < axis_length) {
            std::size_t half = (axis_length / (2 * blocks)) * pitch;
            const auto& table = Inverse ? inverse_roots : roots;
            for (std::size_t base = 0; base < length; base += axis_length * pitch) {
                for (std::size_t b = 0; b < blocks; ++b) {
                    NttRoot w = table[b];
                    u32* lo = data + base + (2 * b) * half;
                    u32* hi = lo + half;
                    for (std::size_t j = 0; j < half; ++j) {
                        u32 x = lo[j], y = hi[j];
                        if constexpr (P < (u32(1) << 30)) {
                            // Forward outputs lie in [0,4P): only the next
                            // left input needs reduction; Shoup accepts any
                            // uint32_t right input. Inverse maintains [0,2P).
                            if constexpr (Inverse) {
                                lo[j] = reduce(x + y);
                                hi[j] = multiply_root(x + 2*P - y, w);
                            } else {
                                x = reduce(x);
                                y = multiply_root(y, w);
                                lo[j] = x + y;
                                hi[j] = x + 2*P - y;
                            }
                        } else {
                            if (!Inverse) y = multiply_root(y, w);
                            lo[j] = reduce(x + y);
                            u32 diff = reduce(x + range - y);
                            hi[j] = Inverse ? multiply_root(diff, w) : diff;
                        }
                    }
                }
            }
            blocks = Inverse ? blocks / 2 : blocks * 2;
        }
    }
};

struct NttPlan {
    using u32 = std::uint32_t;
    using u64 = std::uint64_t;
    using size = std::size_t;

    static constexpr u32 p0 = 469762049;  // 7*2^26+1, primitive root 3
    static constexpr u32 p1 = 167772161;  // 5*2^25+1, primitive root 3
    static constexpr u32 p2 = 2013265921; // 15*2^27+1, primitive root 31
    static constexpr u64 crt_modulus = u64(p0) * p1;
    static constexpr size word_bits = std::numeric_limits<size>::digits;
    static constexpr size largest = std::numeric_limits<size>::max();

    size n, L, W;
    u64 top_mask;
    size digit_bits = 0, digits = 0, stride = 0, primes = 0;
    size length = 0, spectra_words = 0, scratch_words = 0;
    size radix, axes = 0;
    std::array<size, word_bits> dimensions{};
    NttPrime<p0> first;
    NttPrime<p1> second;
    NttPrime<p2> third;

    explicit NttPlan(size degree, size precision, size axis_radix = size(1) << 24,
                     size minimum_primes = 1, bool for_sums = false)
        : n(degree), L(precision), W(1 + (precision - 1) / 64),
          top_mask(precision % 64 ? (u64(1) << (precision % 64)) - 1 : ~u64(0)),
          radix(axis_radix) {
        if (!n || !L || !minimum_primes || minimum_primes > 3 ||
            radix < 2 || radix > (size(1) << 24) || (radix & (radix - 1)))
            throw std::invalid_argument("invalid NTT dimensions");

        // For a given output polynomial degree there are <=n coefficient
        // pairs, each contributing <=d=ceil(L/B) digit pairs at a digit
        // position. Zero spacing 2d-1 prevents any cross-degree alias.
        // Thus EVERY integer cell is <=n*d*(2^B-1)^2, even for all ones.
        // Pick a strict CRT bound using division, never a wrapping estimate.
        // At n,L<=8192, B=16 gives <=2^22*65535^2 < 2^54 < p0*p1.
        // For very large shapes, a third prime gives a product >2^87.
        // Then n*d <= 2^(87-2B) suffices (the squared digit bound is
        // strictly less than 2^(2B)). Even B=11 admits every addressable
        // number of terms on a 64-bit host. Size products are checked below.
        for (size count = minimum_primes; count <= 3; ++count) {
            if (count == 3 && length) break;
            for (size bits = 1; bits <= std::min<size>(27, L); ++bits) {
                size d = 1 + (L - 1) / bits;
                u64 max_digit = (u64(1) << bits) - 1;
                u64 max_terms;
                if (count == 3) {
                    size exponent = 87 - 2 * bits;
                    max_terms = exponent >= 64 ? ~u64(0) : u64(1) << exponent;
                } else {
                    u64 modulus = count == 1 ? p0 : crt_modulus;
                    max_terms = (modulus - 1) / max_digit / max_digit;
                }
                if (n > max_terms / d) continue;
                if (d > largest / 2) continue;
                size slot = 2 * d - 1;
                if (n - 1 > (largest - d) / slot) continue;
                size used = (n - 1) * slot + d;
                // Split the digit index in radix R when one NTT would
                // exceed a prime's root order. Each axis is padded on its
                // own, so its ordinary product has no cyclic wraparound.
                // All but the last axis have length 2R. On a 64-bit host,
                // R=2^24 needs at most three axes and <=4 carry alternatives.
                size points = 1, k = 0;
                std::array<size, word_bits> dims{};
                while (used > radix && points <= largest / (2 * radix)) {
                    dims[k++] = 2 * radix;
                    points *= 2 * radix;
                    used = 1 + (used - 1) / radix;
                }
                if (used > radix) continue;
                size last = 1;
                while (last < 2 * used - 1) last *= 2;
                if (points > largest / last) continue;
                dims[k++] = last;
                points *= last;
                if (points > largest / sizeof(u32) / count) continue;
                size words = points * count;
                // Minimise transformed words, then the number of stages.
                // Prefer fewer source digits and byte-aligned extraction.
                // For repeated sums the smallest feasible digit width at
                // equal spectral cost leaves the most room under the CRT.
                const auto candidate = std::make_tuple(words, points, for_sums ? bits : d, bits % 8 != 0);
                const auto best = std::make_tuple(spectra_words, length,
                                                  for_sums ? digit_bits : digits, digit_bits % 8 != 0);
                if (spectra_words && candidate >= best) continue;
                digit_bits = bits;
                digits = d;
                stride = slot;
                primes = count;
                length = points;
                scratch_words = spectra_words = words;
                axes = k;
                dimensions = dims;
            }
        }
        if (!length) throw std::length_error("NTT shape exceeds addressable CRT capacity");
    }

    void prepare() {
        size longest = *std::max_element(dimensions.begin(), dimensions.begin() + axes);
        first.prepare(longest, length);
        if (primes >= 2) second.prepare(longest, length);
        if (primes == 3) third.prepare(longest, length);
    }

    template<bool Inverse, u32 P>
    void transform(u32* data, const NttPrime<P>& prime) const {
        size pitch = 1;
        for (size axis = 0; axis < axes; ++axis) {
            prime.template axis<Inverse>(data, length, dimensions[axis], pitch);
            pitch *= dimensions[axis];
        }
    }

    size input_index(size k) const {
        size pos = 0, pitch = 1;
        for (size i = 1; i < axes; ++i) {
            pos += (k % radix) * pitch;
            k /= radix;
            pitch *= 2 * radix;
        }
        return pos + k * pitch;
    }

    void forward(u32* spectrum, const u64* elem) const {
        std::fill_n(spectrum, length, 0u);
        u64 mask = (u64(1) << digit_bits) - 1;
        for (size i = 0; i < n; ++i) {
            const u64* coeff = elem + i * W;
            for (size j = 0; j < digits; ++j) {
                size bit = j * digit_bits, limb = bit / 64, shift = bit % 64;
                u64 word = coeff[limb];
                if (limb == W - 1) word &= top_mask;
                u64 value = word >> shift;
                if (shift + digit_bits > 64 && limb + 1 < W) {
                    u64 next = coeff[limb + 1];
                    if (limb + 2 == W) next &= top_mask;
                    value |= next << (64 - shift);
                }
                size k = i * stride + j;
                spectrum[axes == 1 ? k : input_index(k)] = u32(value & mask);
            }
        }
        for (size i = 1; i < primes; ++i) std::copy_n(spectrum, length, spectrum + i * length);
        transform<false>(spectrum, first);
        if (primes >= 2) transform<false>(spectrum + length, second);
        if (primes == 3) transform<false>(spectrum + 2 * length, third);
    }

    template<u32 P>
    void inverse_product(u32* out, const u32* a, const u32* b,
                         const NttPrime<P>& prime) const {
        // Cached residues are 32-bit, so their product fits uint64_t.
        for (size i = 0; i < length; ++i) out[i] = u32(u64(a[i]) * b[i] % P);
        transform<true>(out, prime);
    }

    // Nonnegative cell bound for one convolution: n * digits * (2^B-1)^2.
    // Divide successively, so neither that product nor a factor-weighted bound
    // ever has to be represented. Rounding down commutes with integer division.
    u64 weight_limit() const {
#if defined(__SIZEOF_INT128__)
        const wide modulus = primes == 1 ? wide(p0) :
            primes == 2 ? wide(crt_modulus) : wide(crt_modulus)*p2;
#else
        // A conservative two-prime bound also works for a three-prime plan.
        const u64 modulus = primes == 1 ? p0 : crt_modulus;
#endif
        const u64 max_digit = (u64(1) << digit_bits) - 1;
        const auto limit = (modulus-1) / n / digits / max_digit / max_digit;
        return limit > ~u64(0) ? ~u64(0) : u64(limit);
    }

    template<u32 P>
    void add_points(u32* dst, const u32* a, const u32* b, u64 factor, bool first_term) const {
        const u32 f = u32(factor % P);
        for (size i = 0; i < length; ++i) {
            u32 v = u32(u64(a[i]) * b[i] % P);
            if (f != 1) v = u32(u64(v) * f % P);
            if (!first_term) {
                v += dst[i]; // both residues are canonical and 2P fits in u32
                if (v >= P) v -= P;
            }
            dst[i] = v;
        }
    }

    void add_products(u32* sum, const u32* a, const u32* b, u64 f, bool first_term) const {
        add_points<p0>(sum, a, b, f, first_term);
        if (primes >= 2) add_points<p1>(sum+length, a+length, b+length, f, first_term);
        if (primes == 3) add_points<p2>(sum+2*length, a+2*length, b+2*length, f, first_term);
    }

    template<u32 P>
    u32 gather(const u32* data, size k, size axis, size pitch) const {
        // Each padded axis stores exponents 0..2R-2. For a low radix
        // digit r there are two representatives r and r+R, the latter
        // consuming one unit from the next exponent. Their sum restores
        // the 1D integer convolution at position k.
        if (axis + 1 == axes) return k < dimensions[axis] ? data[k * pitch] : 0;
        size r = k % radix;
        k /= radix;
        size next = pitch * dimensions[axis];
        u32 x = gather<P>(data + r * pitch, k, axis + 1, next);
        if (k && r < radix - 1) {
            u32 y = gather<P>(data + (r + radix) * pitch, k - 1, axis + 1, next);
            x = NttPrime<P>::reduce(x + y);
        }
        return x;
    }

    template<bool Tensor, u32 P>
    u32 residue(const u32* data, size k, const NttPrime<P>& prime) const {
        u32 value = Tensor ? gather<P>(data, k, 0, 1) : data[k];
        return u32(u64(value) * prime.inverse_length % P);
    }

    template<size Count, bool Tensor>
    void unpack(u64* out, const u32* raw) const {
        constexpr u32 inv_p0 = NttPrime<p1>::power(p0 % p1, p1 - 2);
        u64 mask = (u64(1) << digit_bits) - 1;
        for (size i = 0; i < n + (n - 1); ++i) {
            u64* coeff = out + i * W;
            std::fill_n(coeff, W, u64(0));
            u64 carry = 0, carry_high = 0;
            for (size j = 0; j < digits; ++j) {
                size k = i * stride + j;
                u64 x = residue<Tensor>(raw, k, first);
                if constexpr (Count >= 2) {
                    u32 y = residue<Tensor>(raw + length, k, second);
                    u32 delta = y + p1 - u32(x % p1);
                    x += u64(p0) * (u64(delta) * inv_p0 % p1);
                }
                // The nonnegative Garner representative is the exact cell.
                // For one/two primes, even 2*(p0*p1) fits in a word.
                if constexpr (Count == 3) {
                    constexpr u32 inv = NttPrime<p2>::power(u32(crt_modulus % p2), p2 - 2);
                    u32 y = residue<Tensor>(raw + 2 * length, k, third);
                    u32 delta = y + p2 - u32(x % p2);
                    u64 t = u64(delta) * inv % p2;
                    // x + (p0*p1)*t + incoming carry in two 64-bit words.
                    u64 low = u64(u32(crt_modulus)) * t;
                    u64 high = (crt_modulus >> 32) * t;
                    u64 product = low + (high << 32);
                    high = (high >> 32) + (product < low);
                    x += product;
                    high += x < product;
                    x += carry;
                    high += carry_high + (x < carry);
                    carry = (x >> digit_bits) | (high << (64 - digit_bits));
                    carry_high = high >> digit_bits;
                } else {
                    x += carry;
                    carry = x >> digit_bits;
                }
                u64 digit = x & mask;
                size bit = j * digit_bits, limb = bit / 64, shift = bit % 64;
                coeff[limb] |= digit << shift;
                if (shift + digit_bits > 64 && limb + 1 < W)
                    coeff[limb + 1] |= digit >> (64 - shift);
            }
            coeff[W - 1] &= top_mask;
        }
    }

    void convolve(u64* out, const u32* a, const u32* b, u32* scratch) const {
        inverse_product(scratch, a, b, first);
        if (primes >= 2) inverse_product(scratch + length, a + length, b + length, second);
        if (primes == 3) inverse_product(scratch + 2 * length, a + 2 * length, b + 2 * length, third);
        unpack_product(out, scratch);
    }

    void invert_sum(u64* out, u32* sum) const {
        transform<true>(sum, first);
        if (primes >= 2) transform<true>(sum + length, second);
        if (primes == 3) transform<true>(sum + 2 * length, third);
        unpack_product(out, sum);
    }

    void unpack_product(u64* out, const u32* scratch) const {
        if (primes == 3) {
            if (axes == 1) unpack<3, false>(out, scratch);
            else unpack<3, true>(out, scratch);
        } else if (primes == 2) {
            if (axes == 1) unpack<2, false>(out, scratch);
            else unpack<2, true>(out, scratch);
        } else {
            if (axes == 1) unpack<1, false>(out, scratch);
            else unpack<1, true>(out, scratch);
        }
    }
};

} // namespace detail

// dst and src may have the same base address. A widening caller supplies
// canonical source coefficients, since src_W alone does not specify src_L.
inline void repack_precision(std::uint64_t* dst, std::size_t dst_W,
                             const std::uint64_t* src, std::size_t src_W,
                             std::size_t n, std::uint64_t dst_top_mask) {
    detail::positive(dst_W);
    detail::positive(src_W);
    const auto keep = std::min(src_W, dst_W);
    for (std::size_t j = 0; j < n; ++j) {
        const auto i = dst == src && dst_W > src_W ? n-1-j : j;
        auto* d = dst + i*dst_W;
        std::memmove(d, src + i*src_W, keep*sizeof(*d));
        std::fill(d+keep, d+dst_W, 0);
        d[dst_W-1] &= dst_top_mask;
    }
}

class RingRL;

struct Workspace {
    explicit Workspace(const RingRL& ring);
    Workspace(const Workspace&) = delete;
    Workspace& operator=(const Workspace&) = delete;
private:
    friend class RingRL;
    const RingRL* owner;
    bool ntt_ready = false;
    std::vector<std::uint64_t> product, result, quotient, aux_product, karatsuba_scratch;
    std::vector<std::uint32_t> fa, fb, scratch;
#if defined(__SIZEOF_INT128__)
    std::vector<detail::wide> wide_product;
#endif
};

struct NttRep {
    explicit NttRep(const RingRL& ring);
private:
    friend class RingRL;
    const RingRL* owner;
    bool ready = false;
    std::vector<std::uint32_t> values;
};

// A checked sum of weighted convolution spectra, consumed by add_ntt_sum.
class NttSum {
public:
    explicit NttSum(const RingRL& ring);
    NttSum(const NttSum&) = delete;
    NttSum& operator=(const NttSum&) = delete;
    bool empty() const { return weight == 0; }
private:
    friend class RingRL;
    const RingRL* owner;
    std::uint64_t weight = 0;
    std::vector<std::uint32_t> values;
};

class RingRL {
    using limb = std::uint64_t;
    using size = std::size_t;
public:
    const size n, L, W, words;
    const limb top_mask;

    RingRL(size n_, size L_, const int* lower, size lower_count, bool for_sums = false)
        : RingRL(n_, L_, for_sums) {
        set_modulus(lower, lower_count);
    }
    // Keep the int exponent ABI used by the native kernel while allowing indices
    // wider than int. The plain nullptr/zero case selects the int overload.
    template<class Index, std::enable_if_t<std::is_same<Index, size>::value, int> = 0>
    RingRL(size n_, size L_, const Index* lower, size lower_count) : RingRL(n_, L_) {
        set_modulus(lower, lower_count);
    }

    // Number of uint32_t words per cached operand, across all primes.
    size ntt_words() const noexcept { return plan.spectra_words; }
    size ntt_length() const noexcept { return plan.length; }
    size ntt_digit_bits() const noexcept { return plan.digit_bits; }

    bool direct_product(size na, size nb) const { return prefer_direct(na, nb, false); }
    limb ntt_weight_limit() const { return max_weight; }

    // If this would reach the CRT modulus, leave the sum untouched. Overflow
    // of the weight itself is impossible because max_weight is a limb.
    bool try_add_ntt(NttSum& sum, const NttRep& a, const NttRep& b, limb f) const {
        if (sum.owner != this) throw std::invalid_argument("sum belongs to another ring");
        check(a, true); check(b, true);
        if (f > max_weight - sum.weight) return false;
        if (f) {
            plan.add_products(sum.values.data(), a.values.data(), b.values.data(), f, sum.empty());
            sum.weight += f;
        }
        return true;
    }

    void add_ntt_sum(limb* dst, NttSum& sum, Workspace& ws,
                     const limb* common_factor, size len) const {
        if (sum.owner != this) throw std::invalid_argument("sum belongs to another ring");
        check(ws);
        if (len > W || (len && !common_factor)) throw std::invalid_argument("invalid common scalar");
        if (sum.empty()) return;
        ensure_ntt(ws);
        plan.invert_sum(ws.product.data(), sum.values.data());
        reduce(ws.result.data(), 2*n-1, ws);
        if (len == 1 && common_factor[0] == 1) add_inplace(dst,ws.result.data());
        else accumulate_scaled(dst,common_factor,len,ws);
        sum.weight = 0;
    }

    void canonicalize(limb* a) const {
        if (top_mask != ~limb(0))
            for (size i = W-1; i < words; i += W) a[i] &= top_mask;
    }
    std::ptrdiff_t poly_degree(const limb* a) const {
        for (size i = n; i--;) {
            const limb* p = a + i*W;
            if (p[W-1] & top_mask) return std::ptrdiff_t(i);
            for (size j = 0; j < W-1; ++j)
                if (p[j]) return std::ptrdiff_t(i);
        }
        return -1;
    }
    bool is_zero(const limb* a) const { return poly_degree(a) < 0; }
    bool is_scalar(const limb* a) const { return poly_degree(a) <= 0; }
    void set_zero(limb* out) const { std::fill_n(out, words, limb(0)); }
    void set_u64(limb* out, limb v) const {
        set_zero(out);
        out[0] = W == 1 ? v & top_mask : v;
    }
    void set_one(limb* out) const { set_u64(out, 1); }

    void add(limb* out, const limb* a, const limb* b) const { add_sub<false>(out, a, b); }
    void sub(limb* out, const limb* a, const limb* b) const { add_sub<true>(out, a, b); }
    void add_inplace(limb* dst, const limb* src) const { add(dst, dst, src); }

    void mul_scalar_u64(limb* out, const limb* a, limb s) const { scale_word<false>(out, a, s); }
    void mul_add_scalar_u64(limb* dst, const limb* a, limb s) const { scale_word<true>(dst, a, s); }
    void mul_scalar_limbs(limb* out, const limb* a, const limb* s, size len) const {
        scale_limbs<false>(out, a, s, len);
    }
    void mul_add_scalar_limbs(limb* dst, const limb* a, const limb* s, size len) const {
        scale_limbs<true>(dst, a, s, len);
    }

    void mul(limb* out, const limb* a, const limb* b, Workspace& ws) const {
        mul_deg(out, a, b, poly_degree(b), ws);
    }
    void mul_deg(limb* out, const limb* a, const limb* b, std::ptrdiff_t deg_b,
                 Workspace& ws) const {
        check(ws);
        if (deg_b < -1 || (deg_b >= 0 && size(deg_b) >= n))
            throw std::invalid_argument("invalid degree bound");
        auto deg_a = poly_degree(a);
        if (deg_a < 0 || deg_b < 0) { set_zero(out); return; }
        if (deg_a < deg_b) {
            std::swap(a, b);
            std::swap(deg_b, deg_a);
        }
        multiply(out, a, b, size(deg_a)+1, size(deg_b)+1, ws);
    }
    // Ordinary polynomial convolution over Z/2^(64W), followed by projection
    // to R_L. Lengths bound the number of input coefficients actually read.
    void mul_karatsuba(limb* out, const limb* a, const limb* b, size na, size nb,
                       Workspace& ws) const {
        check(ws);
        if (na > n || nb > n) throw std::invalid_argument("invalid Karatsuba lengths");
        if (!na || !nb) { set_zero(out); return; }
        if (na < nb) { std::swap(na,nb); std::swap(a,b); }
        karatsuba::convolve(ws.product.data(), a, b, na, nb, W, ws.karatsuba_scratch);
        reduce(out, na+nb-1, ws);
    }
    void square(limb* out, const limb* a, Workspace& ws) const {
        check(ws);
        const auto deg = poly_degree(a);
        if (deg < 0) { set_zero(out); return; }
        const size count = size(deg)+1;
        if (prefer_direct(count, count, true))
            direct(out, a, a, count, count, true, ws);
        else
            square_ntt(out, a, ws);
    }

    void mul_schoolbook(limb* out, const limb* a, const limb* b, Workspace& ws) const {
        check(ws);
        direct(out, a, b, n, n, false, ws);
    }
    void square_schoolbook(limb* out, const limb* a, Workspace& ws) const {
        check(ws);
        direct(out, a, a, n, n, true, ws);
    }
    void mul_ntt(limb* out, const limb* a, const limb* b, Workspace& ws) const {
        check(ws);
        ensure_ntt(ws);
        plan.forward(ws.fa.data(), a);
        plan.forward(ws.fb.data(), b);
        from_spectra(out, ws.fa.data(), ws.fb.data(), ws);
    }
    void square_ntt(limb* out, const limb* a, Workspace& ws) const {
        check(ws);
        ensure_ntt(ws);
        plan.forward(ws.fa.data(), a);
        from_spectra(out, ws.fa.data(), ws.fa.data(), ws);
    }
    // Reduce an ordinary convolution supplied by another multiplication
    // algorithm. Each coefficient occupies W limbs, including any padding.
    void reduce_product(limb* out, const limb* coefficients, size count, Workspace& ws) const {
        check(ws);
        if (count > 2*n-1 || (count && !coefficients))
            throw std::invalid_argument("invalid unreduced product");
        if (count) std::copy_n(coefficients, count*W, ws.product.data());
        reduce(out, count, ws);
    }
    void to_ntt(NttRep& rep, const limb* a, Workspace& ws) const {
        check(ws);
        check(rep, false);
        ensure_ntt(ws);
        plan.forward(rep.values.data(), a);
        rep.ready = true;
    }
    void mul_from_ntt(limb* out, const NttRep& a, const NttRep& b, Workspace& ws) const {
        check(ws); check(a, true); check(b, true);
        from_spectra(out, a.values.data(), b.values.data(), ws);
    }
    void mul_add_u64(limb* dst, const limb* a, const limb* b, limb f, Workspace& ws) const {
        check(ws);
        mul(ws.result.data(), a, b, ws);
        mul_add_scalar_u64(dst, ws.result.data(), f);
    }
    void mul_add_limbs(limb* dst, const limb* a, const limb* b, const limb* f,
                       size len, Workspace& ws) const {
        check(ws);
        mul(ws.result.data(), a, b, ws);
        accumulate_scaled(dst, f, len, ws);
    }
    void mul_add_from_ntt_u64(limb* dst, const NttRep& a, const NttRep& b,
                              limb f, Workspace& ws) const {
        check(ws);
        mul_from_ntt(ws.result.data(), a, b, ws);
        mul_add_scalar_u64(dst, ws.result.data(), f);
    }
    void mul_add_from_ntt_limbs(limb* dst, const NttRep& a, const NttRep& b,
                                const limb* f, size len, Workspace& ws) const {
        check(ws);
        mul_from_ntt(ws.result.data(), a, b, ws);
        accumulate_scaled(dst, f, len, ws);
    }

private:
    friend struct Workspace;
    friend struct NttRep;
    const size product_words;
    std::vector<size> powers;
    mutable detail::NttPlan plan;
    mutable std::once_flag prepare_once;
    mutable std::vector<std::uint32_t> inverse_spectrum, modulus_spectrum;

    const double transform_cost;
    const limb max_weight;

    RingRL(size n_, size L_, bool for_sums = false)
        : n(detail::positive(n_)), L(detail::positive(L_)), W(1+(L-1)/64),
          words(detail::checked_product(n, W)),
          top_mask(L%64 ? (limb(1) << (L%64))-1 : ~limb(0)),
          product_words(detail::full_product_words(n, W)), plan(n, L, size(1)<<24, 1, for_sums),
          transform_cost(transform_work()), max_weight(plan.weight_limit()) {}

    template<class Index>
    void set_modulus(const Index* lower, size lower_count) {
        if (lower_count > n || (lower_count && !lower))
            throw std::invalid_argument("invalid lower exponent list");
        powers.reserve(lower_count);
        for (size i = 0; i < lower_count; ++i) {
            const size exponent = static_cast<size>(lower[i]);
            if (exponent >= n)
                throw std::invalid_argument("exponent outside ring degree");
            powers.push_back(exponent);
        }
        std::sort(powers.begin(), powers.end());
        if (std::adjacent_find(powers.begin(), powers.end()) != powers.end())
            throw std::invalid_argument("duplicate lower exponent");
    }

    void check(const Workspace& ws) const {
        if (ws.owner != this) throw std::invalid_argument("workspace belongs to another ring");
    }
    void check(const NttRep& rep, bool needs_value) const {
        if (rep.owner != this || rep.values.size() != plan.spectra_words || (needs_value && !rep.ready))
            throw std::invalid_argument("incompatible or uninitialized spectrum");
    }

    template<bool Sub>
    void add_sub(limb* out, const limb* a, const limb* b) const {
        if (W == 1) {
            for (size i = 0; i < n; ++i)
                out[i] = (Sub ? a[i]-b[i] : a[i]+b[i]) & top_mask;
            return;
        }
        for (size i = 0; i < words; i += W) {
            limb carry = 0;
            for (size j = i; j < i+W; ++j)
                out[j] = Sub ? detail::sub_word(a[j], b[j], carry)
                             : detail::add_word(a[j], b[j], carry);
            out[i+W-1] &= top_mask;
        }
    }

    template<bool Add>
    void scale_word(limb* dst, const limb* a, limb s) const {
        if (W == 1) {
            for (size i = 0; i < n; ++i)
                dst[i] = ((Add ? dst[i] : 0) + a[i]*s) & top_mask;
            return;
        }
        for (size i = 0; i < words; i += W) {
            limb carry = 0;
            for (size j = i; j < i+W; ++j)
                dst[j] = detail::mac_word(a[j], s, Add ? dst[j] : 0, carry);
            dst[i+W-1] &= top_mask;
        }
    }

    template<bool Add>
    void scale_limbs(limb* dst, const limb* a, const limb* s, size len) const {
        if (len > W) throw std::invalid_argument("scalar exceeds coefficient width");
        while (len && !s[len-1]) --len;
        if (len < 2) { scale_word<Add>(dst, a, len ? s[0] : 0); return; }
        if (dst != a) {
            if (!Add) set_zero(dst);
            for (size i = 0; i < words; i += W) {
                for (size j = 0; j < len; ++j) {
                    limb carry = 0;
                    for (size k = 0; k < W-j; ++k)
                        dst[i+j+k] = detail::mac_word(a[i+k], s[j], dst[i+j+k], carry);
                }
                dst[i+W-1] &= top_mask;
            }
            return;
        }
        for (size i = 0; i < words; i += W) {
            // Descending source rows leave every unread a[j] intact even when dst == a.
            for (size j = W; j--;) {
                const limb v = a[i+j];
                if (!Add) dst[i+j] = 0;
                limb carry = 0;
                const size k_end = std::min(W-j, len);
                for (size k = 0; k < k_end; ++k)
                    dst[i+j+k] = detail::mac_word(v, s[k], dst[i+j+k], carry);
                for (size k = j+k_end; k < W && carry; ++k) {
                    const limb sum = dst[i+k] + carry;
                    carry = sum < carry;
                    dst[i+k] = sum;
                }
            }
            dst[i+W-1] &= top_mask;
        }
    }

    // result already contains the reduced product. Large arbitrary-width
    // factors can use the same NTT workspace as a scalar polynomial.
    void accumulate_scaled(limb* dst, const limb* f, size len, Workspace& ws) const {
        if (len > W) throw std::invalid_argument("scalar exceeds coefficient width");
        while (len && !f[len-1]) --len;
        if (len < 2 || double(words)*len <= 4.0*transform_cost) {
            mul_add_scalar_limbs(dst, ws.result.data(), f, len);
            return;
        }
        auto* scalar = ws.product.data();
        set_zero(scalar);
        std::copy_n(f, len, scalar);
        mul_ntt(ws.result.data(), ws.result.data(), scalar, ws);
        add_inplace(dst, ws.result.data());
    }

    double transform_work() const {
        size k = plan.length, stages = 0;
        while (k > 1) { k >>= 1; ++stages; }
        return double(plan.spectra_words) * double(stages+1);
    }

    bool prefer_direct(size na, size nb, bool squaring) const {
        // Calibrated with forced direct/NTT timings. Counting actual padded
        // spectral words captures jumps at powers of two and one-prime plans.
        const double units = W == 1 ? 1.0 : W == 2 ? 3.0 : double(W)*(double(W)+1)/2;
        double ratio;
        if (W == 1 && plan.primes == 1) ratio = squaring ? 6.7 : 4.8;
        else if (W == 1) ratio = squaring ? 4.6 : 3.3;
        else if (W == 2) ratio = squaring ? 5.5 : 3.8;
        else if (W == 3) ratio = squaring ? 1.55 : 1.1;
        else if (W == 4) ratio = squaring ? 1.75 : 1.3;
        else ratio = squaring ? 2.05 : 1.5;
        return double(na)*double(nb)*units <= ratio*transform_cost;
    }

    void multiply(limb* out, const limb* a, const limb* b, size na, size nb,
                  Workspace& ws) const {
        if (nb == 1) {
            size len = W;
            while (len > 1 && !b[len-1]) --len;
            if (len == 1 || double(words)*len <= 4.0*transform_cost) {
                // Copy only when the output aliases the scalar's storage.
                if (out == b) { std::copy_n(b, len, ws.product.data()); b = ws.product.data(); }
                mul_scalar_limbs(out, a, b, len);
                return;
            }
        }
        if (prefer_direct(na, nb, false)) direct(out, a, b, na, nb, false, ws);
        else mul_ntt(out, a, b, ws);
    }

    template<class T, class Load>
    static void direct_native(T* c, const limb* a, const limb* b, size na, size nb,
                              bool squaring, Load load) {
        const size used = na+nb-1;
        std::fill_n(c, used, T(0));
        if (squaring) {
            for (size i = 0; i < na; ++i) {
                const T x = load(a,i);
                for (size j = 0; j < i; ++j) c[i+j] += x*load(a,j);
            }
            for (size i = 0; i < used; ++i) c[i] += c[i];
            for (size i = 0; i < na; ++i) { const T x = load(a,i); c[2*i] += x*x; }
        } else {
            for (size i = 0; i < na; ++i) {
                const T x = load(a,i);
                for (size j = 0; j < nb; ++j) c[i+j] += x*load(b,j);
            }
        }
    }

    void direct(limb* out, const limb* a, const limb* b, size na, size nb,
                bool squaring, Workspace& ws) const {
        const size used = na+nb-1;
        auto* c = ws.product.data();
        if (W == 1) {
            direct_native(c, a, b, na, nb, squaring, [](const limb* p, size i) { return p[i]; });
#if defined(__SIZEOF_INT128__)
        } else if (W == 2) {
            auto* t = ws.wide_product.data();
            direct_native(t, a, b, na, nb, squaring,
                          [](const limb* p, size i) { return detail::load_wide(p+2*i); });
            for (size i = 0; i < used; ++i) {
                c[2*i] = limb(t[i]); c[2*i+1] = limb(t[i] >> 64);
            }
#endif
        } else {
            std::fill_n(c, used*W, limb(0));
            for (size i = 0; i < na; ++i) {
                const size stop = squaring ? i : nb;
                for (size j = 0; j < stop; ++j)
                    detail::coefficient_mac(c+(i+j)*W, a+i*W, b+j*W, W);
            }
            if (squaring) {
                for (size i = 0; i < used*W; i += W) {
                    limb carry = 0;
                    for (size k = i; k < i+W; ++k) c[k] = detail::add_word(c[k], c[k], carry);
                }
                for (size i = 0; i < na; ++i)
                    detail::coefficient_mac(c+2*i*W, a+i*W, a+i*W, W);
            }
        }
        reduce(out, used, ws);
    }

    void from_spectra(limb* out, const std::uint32_t* a, const std::uint32_t* b,
                      Workspace& ws) const {
        ensure_ntt(ws);
        plan.convolve(ws.product.data(), a, b, ws.scratch.data());
        reduce(out, 2*n-1, ws);
    }

    bool fast_remainder(size used) const {
        return used > n && double(used-n)*double(powers.size())*double(W) >
                           2.0*transform_cost;
    }

    void ensure_ntt(Workspace& ws) const {
        if (ws.ntt_ready) return;
        ws.fa.resize(plan.spectra_words);
        ws.fb.resize(plan.spectra_words);
        ws.scratch.resize(plan.scratch_words);
        prepare(ws);
        ws.ntt_ready = true;
    }

    void prepare(Workspace& ws) const {
        std::call_once(prepare_once, [&] {
            plan.prepare();
            if (!fast_remainder(2*n-1)) return;
            inverse_spectrum.resize(plan.spectra_words);
            modulus_spectrum.resize(plan.spectra_words);
            auto* f = ws.quotient.data();
            set_zero(f);
            for (const size j : powers) f[j*W] = 1;
            plan.forward(modulus_spectrum.data(), f);

            // Reverse F has constant coefficient 1. Newton iteration
            // g <- g*(2 - rev(F)*g) doubles its number of correct X-adic
            // coefficients, over Z/2^L just as over any commutative ring.
            set_one(f);
            for (const size j : powers) if (j) f[(n-j)*W] = 1;
            plan.forward(ws.fb.data(), f);
            set_one(f);
            for (size precision = 1; precision < n-1;) {
                const size next = std::min(2*precision, n-1);
                plan.forward(inverse_spectrum.data(), f);
                plan.convolve(ws.product.data(), ws.fb.data(), inverse_spectrum.data(),
                              ws.scratch.data());
                set_u64(f, 2);
                for (size i = 0; i < next*W; i += W) {
                    limb borrow = 0;
                    for (size j = i; j < i+W; ++j)
                        f[j] = detail::sub_word(f[j], ws.product[j], borrow);
                }
                plan.forward(ws.fa.data(), f);
                plan.convolve(ws.product.data(), inverse_spectrum.data(), ws.fa.data(),
                              ws.scratch.data());
                std::copy_n(ws.product.data(), next*W, f);
                precision = next;
            }
            plan.forward(inverse_spectrum.data(), f);
        });
    }

    void reduce(limb* out, size used, Workspace& ws) const {
        limb* c = ws.product.data();
        if (fast_remainder(used)) {
            // For T=QF+R, rev(Q) = rev(T) / rev(F) mod X^(n-1)
            // when T is padded to 2n-1 coefficients. Only the low n
            // coefficients of T-QF survive. Both products use cached spectra.
            auto* q = ws.quotient.data();
            auto* aux = ws.aux_product.data();
            set_zero(q);
            for (size i = n; i < used; ++i)
                std::copy_n(c+i*W, W, q+(2*n-2-i)*W);
            plan.forward(ws.fa.data(), q);
            plan.convolve(aux, ws.fa.data(), inverse_spectrum.data(), ws.scratch.data());
            for (size i = 0; i < n-1; ++i)
                std::copy_n(aux+(n-2-i)*W, W, q+i*W);
            plan.forward(ws.fa.data(), q);
            plan.convolve(aux, ws.fa.data(), modulus_spectrum.data(), ws.scratch.data());
            sub(out, c, aux);
            return;
        }
        for (size i = used; i-- > n;) {
            const limb* high = c+i*W;
            for (const size j : powers) {
                limb* dst = c+(i-n+j)*W;
                limb borrow = 0;
                for (size k = 0; k < W; ++k)
                    dst[k] = detail::sub_word(dst[k], high[k], borrow);
            }
        }
        const size count = std::min(n,used)*W;
        std::copy_n(c, count, out);
        std::fill(out+count, out+words, 0);
        canonicalize(out);
    }
};

inline Workspace::Workspace(const RingRL& r)
    : owner(&r), product(r.product_words), result(r.words),
      quotient(r.fast_remainder(2*r.n-1) ? r.words : 0),
      aux_product(quotient.empty() ? 0 : r.product_words)
#if defined(__SIZEOF_INT128__)
      , wide_product(r.W == 2 ? 2*r.n-1 : 0)
#endif
{
    // Preparing a dense reciprocal uses the product arena. Do so before
    // a caller places a convolution there. Sparse quotient rings can defer
    // all prime transforms and their scratch until the first actual NTT.
    if (!quotient.empty()) r.ensure_ntt(*this);
}

inline NttRep::NttRep(const RingRL& r) : owner(&r), values(r.plan.spectra_words) {}

inline NttSum::NttSum(const RingRL& r) : owner(&r), values(r.ntt_words()) {}

} // namespace fc_ring
#endif
