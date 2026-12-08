#ifndef FOLDED_CARRIES_TEICHMULLER_SQUARE_HPP
#define FOLDED_CARRIES_TEICHMULLER_SQUARE_HPP

#include "teichmuller_fermat.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace fc_teich {

// Fixed-width Karatsuba convolution for the intermediate sizes between the
// quadratic kernels and NTT. The caller's RingRL handles quotient reduction.
class SquarePlan {
    using Word = std::uint64_t;
    using Size = std::size_t;
    using Kernel = void(*)(Word*, const Word*, Size, Word*);

    const fc_ring::RingRL& owner_;
    Kernel kernel_ = nullptr;
    std::unique_ptr<FermatSquare> fermat_;
    std::vector<Word> buffer_;

    template<Size W>
    static void add(Word* c, const Word* a, const Word* b) {
        Word carry = 0;
        for (Size k = 0; k < W; ++k) c[k] = fc_ring::detail::add_word(a[k], b[k], carry);
    }

    template<Size W>
    static void subtract(Word* c, const Word* b) {
        Word borrow = 0;
        for (Size k = 0; k < W; ++k) c[k] = fc_ring::detail::sub_word(c[k], b[k], borrow);
    }

    static constexpr Size leaf(Size width) { return width <= 4 ? 16 : 6; }

    template<Size W>
    static void product(Word* out, const Word* a, Size length, Word* scratch) {
        if (length <= leaf(W)) {
            std::fill_n(out, 2*length*W, Word(0));
            for (Size i = 0; i < length; ++i)
                for (Size j = 0; j < i; ++j)
                    fc_ring::detail::coefficient_mac(out+(i+j)*W, a+i*W, a+j*W, W);
            for (Size j = 0; j < 2*length-1; ++j)
                add<W>(out+j*W, out+j*W, out+j*W);
            for (Size i = 0; i < length; ++i)
                fc_ring::detail::coefficient_mac(out+2*i*W, a+i*W, a+i*W, W);
            return;
        }
        // (a0 + X^h*a1)^2. Compute the low and high squares in place.
        const Size h = (length+1)/2;
        const Size t = length-h;
        product<W>(out, a, h, scratch);
        product<W>(out+2*h*W, a+h*W, t, scratch);
        Word* sum = scratch;
        Word* middle = sum+h*W;
        for (Size i = 0; i < t; ++i) add<W>(sum+i*W, a+i*W, a+(h+i)*W);
        if (t < h) std::copy_n(a+t*W, W, sum+t*W);
        product<W>(middle, sum, h, middle+2*h*W);
        // Subtract both squares before adding the shifted middle, whose
        // destination overlaps portions of both low and high products.
        for (Size i = 0; i < 2*h-1; ++i) subtract<W>(middle+i*W, out+i*W);
        for (Size i = 0; i < 2*t-1; ++i) subtract<W>(middle+i*W, out+(2*h+i)*W);
        for (Size i = 0; i < length-1; ++i) add<W>(out+(h+i)*W, out+(h+i)*W, middle+i*W);
    }

public:
    SquarePlan(const fc_ring::RingRL& ring, Size lower_count) : owner_(ring) {
        const Size n = ring.n, w = ring.W;
        Size levels = 1;
        for (Size k = ring.ntt_words(); k > 1; k /= 2) ++levels;
        const double transform = double(ring.ntt_words()) * levels;
        double fallback_work = transform;
        Size coefficients = 2*n;
        if (n >= 48 && n <= 2048 && w <= 8 && lower_count <= 8 && (w != 2 || n >= 96)) {
            // Estimate the triangular limb products at the Karatsuba leaves.
            Size length = n, leaves = 1;
            while (length > leaf(w)) {
                length = (length+1)/2;
                leaves *= 3;
                coefficients += 3*length;
            }
            const double work = double(leaves) * length*(length+1)/2 * w*(w+1)/2;
            const double threshold = w == 1 ? 0.65 : (w <= 4 ? 1.1 : 1.75);
            if (transform >= threshold*work) {
                static constexpr Kernel kernels[] = {product<1>, product<2>, product<3>, product<4>,
                                                     product<5>, product<6>, product<7>, product<8>};
                kernel_ = kernels[w-1];
                fallback_work = work;
            }
        }
        fermat_ = make_fermat_square(ring,fallback_work,kernel_ != nullptr);
        if (!fermat_ && kernel_) buffer_.resize(coefficients*w);
    }

    void square(const fc_ring::RingRL& ring, fc_ring::Workspace& ws, Word* out, const Word* a) {
        if (&ring != &owner_) throw std::invalid_argument("square plan belongs to a different ring");
        if (fermat_) {
            if (Size(ring.poly_degree(a)+1) > ring.n/2) fermat_->square(ws,out,a);
            else ring.square(out,a,ws);
            return;
        }
        if (!kernel_) {
            ring.square(out, a, ws);
            return;
        }
        const Size length = Size(ring.poly_degree(a)+1);
        if (!length) {
            ring.set_zero(out);
            return;
        }
        kernel_(buffer_.data(), a, length, buffer_.data()+2*ring.words);
        ring.reduce_product(out, buffer_.data(), 2*length-1, ws);
    }
};

} // namespace fc_teich
#endif
