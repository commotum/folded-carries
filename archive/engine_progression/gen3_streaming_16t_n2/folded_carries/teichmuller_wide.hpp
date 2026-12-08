#ifndef FOLDED_CARRIES_TEICHMULLER_WIDE_HPP
#define FOLDED_CARRIES_TEICHMULLER_WIDE_HPP

#include "binary_frobenius.hpp"
#include "ring_rl.hpp"
#include "teichmuller_newton.hpp"
#include "teichmuller_square.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <exception>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>

namespace fc_teich {

using Word = std::uint64_t;
using Size = std::size_t;

inline Size checked_words(Size a, Size b) {
    if (a > std::vector<Word>().max_size() / b)
        throw std::length_error("Teichmuller buffer size exceeds addressable storage");
    return a * b;
}

// Byte b indexes the canonical remainder of b*X^n over F_2. Squaring first
// interleaves zero bits, then folds the high bytes down from largest to smallest.
class BinaryField {
public:
    const Size n, words;
    const Word mask;
    std::vector<Word> value;

    BinaryField(Size degree, const int* lower, Size count)
        : n(degree), words(1 + (n-1)/64), mask(n%64 ? (Word(1) << (n%64))-1 : ~Word(0)),
          value(words), square_bits(2*words+1), remainder(checked_words(256,words)) {
        auto* modulus = remainder.data()+words;
        for (Size j = 0; j < count; ++j) {
            const Size i = static_cast<Size>(lower[j]);
            if (i >= n || (modulus[i/64] & (Word(1) << (i%64))))
                throw std::invalid_argument("invalid or duplicate lower exponent");
            modulus[i/64] |= Word(1) << (i%64);
        }
        if (n >= 128 && count && count <= 8) {
            sparse.assign(lower,lower+count);
            std::sort(sparse.begin(),sparse.end());
        }
        for (Size bit = 2; bit < 256; bit *= 2) {
            Word* next = remainder.data()+bit*words;
            const Word* prev = remainder.data()+(bit/2)*words;
            const bool reduce = ((prev[(n-1)/64] >> ((n-1)%64)) & 1) != 0;
            Word carry = 0;
            for (Size i = 0; i < words; ++i) {
                next[i] = ((prev[i] << 1) | carry) ^ (reduce ? modulus[i] : 0);
                carry = prev[i] >> 63;
            }
            next[words-1] &= mask;
            for (Size v = 1; v < bit; ++v)
                for (Size i = 0; i < words; ++i)
                    next[v*words+i] = next[i] ^ remainder[v*words+i];
        }
    }

    void square() {
        for (Size i = 0; i < words; ++i) {
            square_bits[2*i] = fc_field::spread32(std::uint32_t(value[i]));
            square_bits[2*i+1] = fc_field::spread32(std::uint32_t(value[i] >> 32));
        }
        reduce(n-1);
    }

    void frobenius(Size steps) {
        if (!sparse.empty()) {
            if (fc_field::frobenius(n,sparse.data(),sparse.size(),value.data(),steps))
                throw std::invalid_argument("invalid sparse binary modulus");
        } else {
            while (steps--) square();
        }
    }

    void prepare_inverse(Size power) {
        const Size backward = power % n;
        forward_steps = (n-backward) % n;
        if (!backward || backward > forward_steps/3) return;
        // In F_2, sqrt(X) = X^(2^(n-1)). Cache its sixteen carryless
        // products with a four-bit polynomial for the shorter backwards walk.
        std::fill(value.begin(),value.end(),Word(0));
        value[0] = 2;
        frobenius(n-1);
        root_products.resize(16*(words+1));
        for (Size bit = 1, k = 0; bit < 16; bit *= 2, ++k) {
            for (Size v = 0; v < bit; ++v) {
                Word* row = root_products.data()+(bit+v)*(words+1);
                std::copy_n(root_products.data()+v*(words+1),words+1,row);
                xor_shifted(row,value.data(),words,k);
            }
        }
        backward_steps = backward;
        forward_steps = 0;
    }

    void inverse_shift() {
        if (forward_steps) frobenius(forward_steps);
        for (Size i = 0; i < backward_steps; ++i) square_root();
    }

    void unpack(Word* out) const {
        for (Size i = 0; i < n; ++i) out[i] = (value[i/64] >> (i%64)) & 1;
    }

private:
    std::vector<Word> square_bits, remainder, root_products;
    std::vector<int> sparse;
    Size forward_steps = 0, backward_steps = 0;

    static void xor_shifted(Word* dst, const Word* row, Size count, Size shift) {
        dst += shift/64;
        const Size k = shift%64;
        if (k == 0) {
            for (Size i = 0; i < count; ++i) dst[i] ^= row[i];
        } else {
            Word carry = 0;
            for (Size i = 0; i < count; ++i) {
                dst[i] ^= (row[i] << k) | carry;
                carry = row[i] >> (64-k);
            }
            dst[count] ^= carry;
        }
    }

    static unsigned even_nibble(unsigned byte) {
        unsigned x = byte & 0x55;
        x = (x | (x >> 1)) & 0x33;
        return (x | (x >> 2)) & 0xf;
    }

    void square_root() {
        // c(X)=E(X)^2 + X*O(X)^2 by splitting even and odd powers.
        // Its unique square root is E(X) + sqrt(X)*O(X).
        std::fill(square_bits.begin(),square_bits.end(),Word(0));
        for (Size byte = 0; byte < (n+7)/8; ++byte) {
            const unsigned v = unsigned((value[byte/8] >> (8*(byte%8))) & 255);
            const Size shift = 4*byte;
            square_bits[shift/64] ^= Word(even_nibble(v)) << (shift%64);
            const Word* row = root_products.data()+even_nibble(v >> 1)*(words+1);
            xor_shifted(square_bits.data(),row,words+1,shift);
        }
        reduce((n-2)/2);
    }

    void reduce(Size high_bits) {
        for (Size block = (high_bits+7)/8; block--;) {
            const Size shift = 8*block, high = n+shift, off = high%64;
            Word byte = square_bits[high/64] >> off;
            if (off > 56) byte |= square_bits[high/64+1] << (64-off);
            const Word* row = remainder.data()+(byte & 255)*words;
            xor_shifted(square_bits.data(),row,words,shift);
        }
        std::copy_n(square_bits.data(), words, value.data());
        value.back() &= mask;
    }


};

struct Stage {
    fc_ring::RingRL ring;
    fc_ring::Workspace ws;
    SquarePlan plan;
    Stage(Size n, Size L, const int* lower, Size count)
        : ring(n, L, lower, count), ws(ring), plan(ring,count) {}
    void square(Word* out, const Word* a) { plan.square(ring,ws,out,a); }
};

class Context {
public:
    Context(Size n, Size L, const int* lower, Size count)
        : field(n, lower, count), seed_precision(NewtonLift::seed_precision(n,L)),
          words(checked_words(n,1+(L-1)/64)) {
        if (n == 1 || L == 1) return;
        // Keep a stage until the transform storage increases or we leave a
        // small direct limb width. Construct twiddles only at retained stages.
        for (Size first = 2; first <= seed_precision;) {
            Size lo = first, hi = seed_precision;
            const Size spectral_words = geometry(n,first);
            while (lo < hi) {
                const Size mid = lo+(hi-lo+1)/2;
                if (small_width(mid) == small_width(first) && geometry(n,mid) <= spectral_words)
                    lo = mid;
                else
                    hi = mid-1;
            }
            stages.push_back(std::make_unique<Stage>(n,lo,lower,count));
            first = lo+1;
        }
        if (seed_precision < L) {
            stages.push_back(std::make_unique<Stage>(n,L,lower,count));
            auto& full = *stages.back();
            newton = std::make_unique<NewtonLift>(full.ring,full.ws,lower,count);
        }
    }

    void run(const Word* input, int input_words, Word* out, bool conjugates) {
        if (!input || !out || input_words < 0 || Size(input_words) != field.words)
            throw std::invalid_argument("expected input/output pointers and ceil(n/64) input words");
        const Size n = field.n;
        const Size total = conjugates ? checked_words(n,words) : words;
        if (!inverse_ready && !stages.empty()) {
            field.prepare_inverse(seed_precision-1);
            inverse_ready = true;
        }
        std::copy_n(input, field.words, field.value.data());
        field.value.back() &= field.mask;
        if (field.value[0] <= 1 &&
            std::all_of(field.value.begin()+1,field.value.end(),[](Word v){ return v == 0; })) {
            std::fill_n(out,total,Word(0));
            if (field.value[0])
                for (Size offset = 0; offset < total; offset += words) out[offset] = 1;
            return;
        }
        field.inverse_shift();
        lift_residue(out);
        if (!conjugates) return;
        for (Size j = 1; j < n; ++j) {
            Word* row = out+j*words;
            if (stages.empty()) {
                field.square();
                field.unpack(row);
            } else {
                Stage& final = *stages.back();
                final.square(row,row-words);
            }
            // Orbit length divides n. For a proper subfield, tile from the
            // known prefix as soon as Frobenius returns to the first row.
            if (n%j == 0 && std::equal(row,row+words,out)) {
                for (Size filled = j; filled < n;) {
                    const Size copy = std::min(filled,n-filled);
                    std::copy_n(out,copy*words,out+filled*words);
                    filled += copy;
                }
                break;
            }
        }
    }

    // Frobenius commutes with reduction and with the Teichmuller section.
    // Walk to the three required preimages in the packed binary field. Each
    // preimage then needs just seed_precision-1 lifted squarings.
    void welch_seeds(const Word* input, int count, Word* out) {
        const Size n = field.n;
        if (!input || !out || count < 0 || Size(count) != field.words ||
            n < 5 || n%2 != 1 || words != n)
            throw std::invalid_argument("invalid narrow Welch seed dimensions");
        std::copy_n(input,field.words,field.value.data());
        field.value.back() &= field.mask;
        std::array<std::pair<Size,Size>,3> targets;
        for (Size i = 0; i < targets.size(); ++i)
            targets[i] = {(i*(n/2)+n-(seed_precision-1)%n)%n,i};
        std::sort(targets.begin(),targets.end());
        Size position = 0;
        for (auto [target,index] : targets) {
            if (position < target) field.frobenius(target-position);
            position = target;
            lift_residue(out+index*n);
        }
    }

private:
    BinaryField field;
    const Size seed_precision, words;
    bool inverse_ready = false;
    std::vector<std::unique_ptr<Stage>> stages;
    std::unique_ptr<NewtonLift> newton;

    void lift_residue(Word* out) {
        field.unpack(out);
        Size valid = 1, width = 1;
        for (auto& stage : stages) {
            auto& ring = stage->ring;
            if (ring.L > seed_precision) break;
            if (width != ring.W)
                fc_ring::repack_precision(out,ring.W,out,width,field.n,ring.top_mask);
            // Squaring gains one correct bit for any initial binary lift.
            for (; valid < ring.L; ++valid) stage->square(out,out);
            width = ring.W;
        }
        if (newton) newton->lift(out);
    }

    static Size small_width(Size bits) { return std::min<Size>(4,1+(bits-1)/64); }
    static Size geometry(Size n, Size bits) {
        return fc_ring::RingRL(n,bits,nullptr,0).ntt_words();
    }
};

inline thread_local char last_error[256] = {};
inline int fail(const char* message) noexcept {
    std::snprintf(last_error,sizeof(last_error),"%s",message);
    return -1;
}

inline int run(void* ctx, const Word* bits, int count, Word* out, bool conjugates) noexcept {
    last_error[0] = '\0';
    try {
        if (!ctx) throw std::invalid_argument("null Teichmuller context");
        static_cast<Context*>(ctx)->run(bits,count,out,conjugates);
        return 0;
    } catch (const std::exception& error) { return fail(error.what()); }
      catch (...) { return fail("unknown Teichmuller error"); }
}
} // namespace fc_teich

// Keep the header ODR-safe in C++ clients and emit callable symbols for ctypes.
#if defined(_WIN32)
#define FC_TEICH_EXPORT __declspec(dllexport)
#elif defined(__GNUC__)
#define FC_TEICH_EXPORT __attribute__((used, visibility("default")))
#else
#define FC_TEICH_EXPORT
#endif

extern "C" {
FC_TEICH_EXPORT inline const char* teich_error() noexcept { return fc_teich::last_error; }

FC_TEICH_EXPORT inline void* teich_ctx_new(int n, int L, const int* lower, int count) noexcept {
    fc_teich::last_error[0] = '\0';
    try {
        if (n < 1 || L < 1 || count < 0 || count > n || (count && !lower))
            throw std::invalid_argument("invalid Teichmuller dimensions or lower exponent list");
        return new fc_teich::Context(n,L,lower,count);
    } catch (const std::exception& error) { fc_teich::fail(error.what()); }
      catch (...) { fc_teich::fail("unknown Teichmuller construction error"); }
    return nullptr;
}
FC_TEICH_EXPORT inline void teich_ctx_free(void* ctx) noexcept {
    delete static_cast<fc_teich::Context*>(ctx);
}
FC_TEICH_EXPORT inline int teich_lift_wide(void* ctx, const std::uint64_t* elem_bits,
                                           int elem_words, std::uint64_t* out_elem) noexcept {
    return fc_teich::run(ctx,elem_bits,elem_words,out_elem,false);
}
FC_TEICH_EXPORT inline int teich_conjugates_wide(void* ctx, const std::uint64_t* elem_bits,
                                                 int elem_words, std::uint64_t* out_conjs) noexcept {
    return fc_teich::run(ctx,elem_bits,elem_words,out_conjs,true);
}

FC_TEICH_EXPORT inline int teich_welch_seeds_wide(void* ctx, const std::uint64_t* elem_bits,
                                                 int elem_words, std::uint64_t* out) noexcept {
    fc_teich::last_error[0] = '\0';
    try {
        if (!ctx) throw std::invalid_argument("null Teichmuller context");
        static_cast<fc_teich::Context*>(ctx)->welch_seeds(elem_bits,elem_words,out);
        return 0;
    } catch (const std::exception& error) { return fc_teich::fail(error.what()); }
      catch (...) { return fc_teich::fail("unknown Welch seed error"); }
}

// Pack one row into the wider bit lanes used for Python's Kronecker product.
// Input and output are disjoint, with least-significant limbs first.
FC_TEICH_EXPORT inline int teich_pack_row_wide(const std::uint64_t* elem, int n, int L,
                                               std::size_t stride, std::uint64_t* out,
                                               std::size_t out_words) noexcept {
    using fc_teich::Size;
    using fc_teich::Word;
    fc_teich::last_error[0] = '\0';
    if (!elem || !out || n < 1 || L < 1 || stride < Size(L) ||
        Size(n) > std::numeric_limits<Size>::max() / stride ||
        out_words != 1 + (Size(n) * stride - 1) / 64)
        return fc_teich::fail("invalid Kronecker packing dimensions or buffers");
    const Size width = 1 + (Size(L)-1)/64;
    const Word top = L%64 ? (Word(1) << (L%64))-1 : ~Word(0);
    std::fill_n(out,out_words,Word(0));
    for (Size i = 0; i < Size(n); ++i) {
        const Size bit = i*stride, offset = bit/64, shift = bit%64;
        for (Size k = 0; k < width; ++k) {
            Word v = elem[i*width+k];
            if (k+1 == width) v &= top;
            out[offset+k] |= v << shift;
            if (shift && offset+k+1 < out_words) out[offset+k+1] |= v >> (64-shift);
        }
    }
    return 0;
}
}
#undef FC_TEICH_EXPORT
#endif
