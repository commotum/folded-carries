#ifndef FOLDED_CARRIES_TEICHMULLER_FERMAT_HPP
#define FOLDED_CARRIES_TEICHMULLER_FERMAT_HPP

#include "ring_rl.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <vector>

namespace fc_teich {

class FermatSquare {
public:
    using Word = std::uint64_t;
    using Size = std::size_t;
    virtual ~FermatSquare() = default;
    virtual void square(fc_ring::Workspace&, Word*, const Word*) = 0;
};

#if defined(__SIZEOF_INT128__)
namespace fermat_detail {

// Exact ordinary convolution in Z/(2^K+1), with N >= 2*n-1 and N | 2K.
// The Nth root 2^(2K/N) is principal: its half power is -1, so terms cancel
// in pairs in every nonconstant Fourier row, including over a composite modulus.
// N is invertible, and n*(2^L-1)^2 < 2^K bounds each integer coefficient.
// Thus the inverse transform recovers the actual coefficient before truncation.
template<std::size_t M>
class Transform final : public FermatSquare {
    using Wide = fc_ring::detail::wide;
    static constexpr Size K = 64*M;
    static_assert((M & (M-1)) == 0, "Fermat limb count must be a power of two");
    struct Point {
        std::array<Word,M> low;
        // Represents low + high*2^K. The canonical special value 2^K (-1)
        // has high=1 and low=0. Butterflies defer carries in this signed digit.
        std::int64_t high;
    };
    const fc_ring::RingRL& ring_;
    const Size ntt_size_, levels_;
    std::vector<Point> points_;
    std::vector<Word> coefficients_;

    static void canonicalize(Point& p) {
        const auto high = p.high;
        if (!high) return;
        p.high = 0;
        // Fold high*2^K as -high. A wrap can require one more unit correction.
        if (high > 0) {
            Word borrow = Word(high);
            for (Size i=0; borrow && i<M; ++i) {
                const Word old = p.low[i];
                p.low[i] -= borrow;
                borrow = old < borrow;
            }
            if (borrow) {
                for (Word& digit : p.low) if (++digit) return;
                p.high = 1;
            }
        } else {
            Word carry = Word(-high);
            for (Size i=0; carry && i<M; ++i) {
                const Word old = p.low[i];
                p.low[i] += carry;
                carry = p.low[i] < old;
            }
            if (carry) {
                for (Word& digit : p.low) if (digit--) return;
                p.low.fill(0);
                p.high = 1;
            }
        }
    }

    static void butterfly(Point& x, Point& y) {
        Word carry = 0, borrow = 0;
        for (Size i=0; i<M; ++i) {
            const Word a = x.low[i], b = y.low[i];
            const Wide sum = Wide(a) + b + carry, diff = Wide(a) - b - borrow;
            x.low[i] = Word(sum);
            y.low[i] = Word(diff);
            carry = Word(sum >> 64);
            borrow = -Word(diff >> 64);
        }
        const auto high = x.high;
        x.high += y.high + std::int64_t(carry);
        y.high = high - y.high - std::int64_t(borrow);
    }

    static void twist(Point& p, Size exponent) {
        if (!exponent) return;
        const bool negative = exponent >= K;
        const Size s = negative ? exponent-K : exponent;
        const Size words = s/64, bits = s%64;
        const Word sign = negative ? ~Word(0) : 0;
        std::array<Word,M> rotated;
        // Rotating moves the top s bits H to the bottom, where 2^K = -1
        // gives them negative sign. Complementing those bits contributes
        // (2^s-1)-H. Add 1-(high+1)*2^s to get the required power product.
        if (bits) {
            const Word partial = (Word(1)<<bits)-1;
            for (Size i=0; i<M; ++i) {
                const Size j = (i+M-words) & (M-1);
                const Word v = (p.low[j]<<bits) | (p.low[(j+M-1)&(M-1)]>>(64-bits));
                const Word mask = i<words ? ~Word(0) : (i==words ? partial : 0);
                rotated[i] = v ^ mask ^ sign;
            }
        } else {
            for (Size i=0; i<M; ++i)
                rotated[i] = p.low[(i+M-words)&(M-1)] ^ (i<words ? ~Word(0) : 0) ^ sign;
        }
        // Negating all K bits reverses the sign of the correction at bit s.
        // Both signs use the same additive constant: 1 = -2^K mod (2^K+1).
        const auto correction = negative ? p.high+1 : -(p.high+1);
        p.low = rotated;
        p.high = -1;
        const bool subtract = correction < 0;
        Wide remain = Wide(subtract ? -correction : correction) << bits;
        for (Size i=words; remain && i<M; ++i) {
            const Word old = p.low[i], unit = Word(remain);
            p.low[i] = subtract ? old-unit : old+unit;
            const bool carry = subtract ? old<unit : p.low[i]<old;
            remain = (remain>>64) + carry;
        }
        // Each stage at most doubles the high tag plus a constant. N <= 4096
        // keeps every tag (and this residual end carry) within signed 64 bits.
        p.high += subtract ? -std::int64_t(remain) : std::int64_t(remain);
    }

    static void square_point(Point& p) {
        canonicalize(p);
        if (p.high) {
            p.high = 0;
            p.low[0] = 1;
            return;
        }
        std::array<Word,2*M> product{};
        for (Size i=0; i<M; ++i) {
            Word carry = 0;
            for (Size j=i+1; j<M; ++j) {
                const Wide sum = Wide(p.low[i])*p.low[j] + product[i+j] + carry;
                product[i+j] = Word(sum);
                carry = Word(sum>>64);
            }
            product[i+M] = carry;
        }
        // Double the off-diagonal products and add each diagonal square.
        Word shift = 0, carry = 0;
        for (Size i=0; i<M; ++i) {
            const Word u = product[2*i], v = product[2*i+1];
            const Wide diagonal = Wide(p.low[i])*p.low[i];
            const Wide low = Wide(Word(diagonal)) + ((u<<1)|shift) + carry;
            const Wide high = (diagonal>>64) + ((v<<1)|(u>>63)) + (low>>64);
            product[2*i] = Word(low);
            product[2*i+1] = Word(high);
            carry = Word(high>>64);
            shift = v>>63;
        }
        Word borrow = 0;
        for (Size i=0; i<M; ++i) {
            const Wide diff = Wide(product[i]) - product[i+M] - borrow;
            p.low[i] = Word(diff);
            borrow = -Word(diff>>64);
        }
        p.high = -std::int64_t(borrow);
    }

public:
    Transform(const fc_ring::RingRL& ring, Size count, Size levels)
        : ring_(ring), ntt_size_(count), levels_(levels), points_(count),
          coefficients_((2*ring.n-1)*ring.W) {}

    void square(fc_ring::Workspace& ws, Word* out, const Word* a) override {
        const auto& ring = ring_;
        std::fill(points_.begin(),points_.end(),Point{});
        for (Size i=0; i<ring.n; ++i) {
            std::copy_n(a+i*ring.W,ring.W,points_[i].low.begin());
            points_[i].low[ring.W-1] &= ring.top_mask;
        }
        // DIF forward and DIT inverse share bit-reversed frequency order.
        for (Size length=ntt_size_; length>=2; length/=2) {
            const Size half = length/2, step = 2*K/length;
            for (Size base=0; base<ntt_size_; base+=length)
                for (Size j=0; j<half; ++j) {
                    Point& y = points_[base+j+half];
                    butterfly(points_[base+j],y);
                    twist(y,j*step);
                }
        }
        for (auto& p : points_) square_point(p);
        for (Size length=2; length<=ntt_size_; length*=2) {
            const Size half = length/2, step = 2*K/length;
            for (Size base=0; base<ntt_size_; base+=length)
                for (Size j=0; j<half; ++j) {
                    Point& y = points_[base+j+half];
                    twist(y,j ? 2*K-j*step : 0);
                    butterfly(points_[base+j],y);
                }
        }
        for (Size i=0; i<2*ring.n-1; ++i) {
            twist(points_[i],2*K-levels_);  // Exact division by transform length.
            canonicalize(points_[i]);
            std::copy_n(points_[i].low.data(),ring.W,coefficients_.data()+i*ring.W);
            coefficients_[(i+1)*ring.W-1] &= ring.top_mask;
        }
        ring.reduce_product(out,coefficients_.data(),2*ring.n-1,ws);
    }
};
} // namespace fermat_detail
#endif

// Compare N*M*(log2(N)+M/2) against the selected alternative. M is the
// number of 64-bit limbs per Fermat residue. The conservative crossover uses
// measured square chains and leaves very narrow precisions on Karatsuba/NTT.
inline std::unique_ptr<FermatSquare> make_fermat_square(const fc_ring::RingRL& ring,
                                                        double alternative_work,
                                                        bool uses_karatsuba) {
#if defined(__SIZEOF_INT128__)
    using Size = std::size_t;
    if (ring.n < 128 || ring.n > 2048 || ring.W < 5 || ring.W > 16) return nullptr;
    Size count = 1, levels = 0;
    while (count < 2*ring.n-1) { count *= 2; ++levels; }
    Size K = std::max<Size>(64,count/2);
    while (K < 2*ring.L + levels-1) K *= 2;
    const Size limbs = K/64;
    const double work = double(count)*limbs*(levels + limbs/2.0);
    if (alternative_work < (uses_karatsuba ? 1.85 : 2.0)*work) return nullptr;
    switch (limbs) {
    case 16: return std::make_unique<fermat_detail::Transform<16>>(ring,count,levels);
    case 32: return std::make_unique<fermat_detail::Transform<32>>(ring,count,levels);
    default: return nullptr;
    }
#else
    (void)ring;
    (void)alternative_work;
    (void)uses_karatsuba;
    return nullptr;
#endif
}

} // namespace fc_teich
#endif
