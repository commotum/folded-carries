#ifndef FOLDED_CARRIES_TEICHMULLER_FERMAT_HPP
#define FOLDED_CARRIES_TEICHMULLER_FERMAT_HPP

#include "ring_rl.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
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

class FermatSpectrum {
public:
    virtual ~FermatSpectrum() = default;
};

class FermatProduct : public FermatSquare {
public:
    using Rep = std::unique_ptr<FermatSpectrum>;
    virtual Rep to_fermat(const Word* a) const = 0;
    virtual Word weight_limit() const = 0;
    virtual bool try_add(const FermatSpectrum& a, const FermatSpectrum& b, Word weight) = 0;
    virtual void finish(Word* out, fc_ring::Workspace& ws) = 0;
    virtual void mul(Word* out, const Word* a, const Word* b, fc_ring::Workspace& ws) = 0;
};

#if defined(__SIZEOF_INT128__)
namespace fermat_detail {

// Exact cyclic convolution in Z/(2^K+1), with N >= n and N | 2K.
// The Nth root 2^(2K/N) is principal: its half power is -1, so terms cancel
// in pairs in every nonconstant Fourier row, including over a composite modulus.
// N is invertible. Each cyclic output has at most n terms (one partner
// per input), so n*(2^L-1)^2 still bounds each integer coefficient.
// Thus the inverse transform recovers the actual coefficient before truncation.
template<std::size_t M>
class Transform final : public FermatProduct {
    using Wide = fc_ring::detail::wide;
    static constexpr Size K = 64*M;
    static_assert((M & (M-1)) == 0, "Fermat limb count must be a power of two");
    struct Point {
        std::array<Word,M> low;
        // Represents low + high*2^K. The canonical special value 2^K (-1)
        // has high=1 and low=0. Butterflies defer carries in this signed digit.
        std::int64_t high;
    };
    struct Spectrum final : public FermatSpectrum {
        const Transform* owner;
        std::vector<Point> data;
        std::vector<Word> tail;
        Spectrum(const Transform* plan, Size length) : owner(plan), data(length) {}
    };
    const fc_ring::RingRL& ring_;
    const Size ntt_size_, levels_, tail_count_;
    const Word max_weight_;
    Word sum_weight_ = 0;
    std::vector<Point> points_;
    std::vector<Word> coefficients_, tail_sum_, tail_product_, tail_scratch_;

    void read_tail(std::vector<Word>& dst, const Word* a) const {
        const Size w = ring_.W;
        dst.resize(tail_count_*w);
        for (Size i=0; i<tail_count_; ++i)
            std::copy_n(a+(ring_.n-1-i)*w,w,dst.data()+i*w);
    }

    // If the ordinary product barely crosses a power of two, one shorter
    // cyclic transform wraps t leading coefficients into its low t cells.
    // Obtain these leading terms from the reversed high ends of both inputs.
    // All tail arithmetic can wrap modulo 2^(64W), even for huge weights.
    void add_tail(const Word* a, const Word* b, Word weight, bool first) {
        const Size w = ring_.W;
        fc_ring::karatsuba::convolve(tail_product_.data(),a,b,tail_count_,tail_count_,
                                     w,tail_scratch_);
        if (first) std::fill(tail_sum_.begin(),tail_sum_.end(),0);
        for (Size i=0; i<tail_sum_.size(); i+=w) {
            Word carry = 0;
            for (Size j=0; j<w; ++j)
                tail_sum_[i+j] = fc_ring::detail::mac_word(
                    tail_product_[i+j],weight,tail_sum_[i+j],carry);
        }
    }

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
        // Since s < K, at most |correction| units spill through the top
        // word. A twist therefore grows |high| by at most 2. A butterfly
        // grows the maximum H to 2H+1. In either transform order each stage
        // gives <= 2H+5; H starts at <= 2 and there are at most 12 stages.
        // Thus even the final inverse-length twist stays below 2^15.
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

    // Forward snapshots are canonical, so the only nonzero high tag in the
    // pointwise multiply is the distinguished residue -1.
    static Point product_point(const Point& a, const Point& b) {
        Point p;
        if (a.high || b.high) {
            if (a.high && b.high) {
                p = Point{};
                p.low[0] = 1;
                return p;
            }
            const Point& v = a.high ? b : a;
            for (Size i=0; i<M; ++i) p.low[i] = ~v.low[i];
            // ~v = 2^K-1-v, so ~v + 2 = -v (mod 2^K+1).
            p.high = -2;
            return p;
        }
        std::array<Word,2*M> product{};
        for (Size i=0; i<M; ++i) {
            Word carry = 0;
            for (Size j=0; j<M; ++j) {
                const Wide v = Wide(a.low[i])*b.low[j] + product[i+j] + carry;
                product[i+j] = Word(v);
                carry = Word(v>>64);
            }
            product[i+M] = carry;
        }
        Word borrow = 0;
        for (Size i=0; i<M; ++i)
            p.low[i] = fc_ring::detail::sub_word(product[i],product[M+i],borrow);
        p.high = -std::int64_t(borrow);
        return p;
    }

    static void accumulate(Point& dst, Point p, Word w, bool first) {
        if (w == 1 && first) { dst = p; return; }
        if (first) dst = Point{};
        if (w == 1) {
            Word carry = 0;
            for (Size i=0; i<M; ++i)
                dst.low[i] = fc_ring::detail::add_word(dst.low[i],p.low[i],carry);
            dst.high += p.high + std::int64_t(carry);
        } else {
            canonicalize(p);
            Word carry = 0;
            for (Size i=0; i<M; ++i) {
                const Wide v = Wide(w)*p.low[i] + dst.low[i] + carry;
                dst.low[i] = Word(v);
                carry = Word(v>>64);
            }
            // When p=-1 its low part is zero and carry=0. In either case
            // fold the full unsigned spill without conversion to a signed tag.
            Word spill = p.high ? w : carry;
            for (Size i=0; spill && i<M; ++i) {
                const Word old = dst.low[i];
                dst.low[i] -= spill;
                spill = old < spill;
            }
            dst.high -= std::int64_t(spill);
        }
        canonicalize(dst);
    }

    void forward(std::vector<Point>& data, const Word* a) const {
        const auto& ring = ring_;
        std::fill(data.begin(),data.end(),Point{});
        for (Size i=0; i<ring.n; ++i) {
            std::copy_n(a+i*ring.W,ring.W,data[i].low.begin());
            data[i].low[ring.W-1] &= ring.top_mask;
        }
        // DIF forward and DIT inverse share bit-reversed frequency order.
        for (Size length=ntt_size_; length>=2; length/=2) {
            const Size half = length/2, step = 2*K/length;
            for (Size base=0; base<ntt_size_; base+=length)
                for (Size j=0; j<half; ++j) {
                    Point& y = data[base+j+half];
                    butterfly(data[base+j],y);
                    twist(y,j*step);
                }
        }
    }

    void inverse(std::vector<Point>& data, Word* out, fc_ring::Workspace& ws) {
        const auto& ring = ring_;
        for (Size length=2; length<=ntt_size_; length*=2) {
            const Size half = length/2, step = 2*K/length;
            for (Size base=0; base<ntt_size_; base+=length)
                for (Size j=0; j<half; ++j) {
                    Point& y = data[base+j+half];
                    twist(y,j ? 2*K-j*step : 0);
                    butterfly(data[base+j],y);
                }
        }
        for (Size i=0; i<std::min(2*ring.n-1,ntt_size_); ++i) {
            if (levels_) twist(data[i],2*K-levels_);  // Exact division by transform length.
            canonicalize(data[i]);
            std::copy_n(data[i].low.data(),ring.W,coefficients_.data()+i*ring.W);
            coefficients_[(i+1)*ring.W-1] &= ring.top_mask;
        }
        for (Size i=0; i<tail_count_; ++i) {
            Word borrow = 0;
            const Word* high = tail_sum_.data()+(tail_count_-1-i)*ring.W;
            for (Size j=0; j<ring.W; ++j) {
                Word& low = coefficients_[i*ring.W+j];
                low = fc_ring::detail::sub_word(low,high[j],borrow);
                coefficients_[(i+ntt_size_)*ring.W+j] = high[j];
            }
        }
        ring.reduce_product(out,coefficients_.data(),2*ring.n-1,ws);
    }

    static Word weight_bound(Size n, Size L) {
        Size ceil_log_n = 0;
        for (Size i = n-1; i; i >>= 1) ++ceil_log_n;
        if (ceil_log_n > K || L > (K-ceil_log_n)/2)
            throw std::invalid_argument("Fermat coefficient does not fit");
        // weight*n*(2^L-1)^2 < weight*2^(2L+ceil_log_n) <= 2^K.
        const Size spare = K-2*L-ceil_log_n;
        return spare < 64 ? Word(1)<<spare : std::numeric_limits<Word>::max();
    }

public:
    Transform(const fc_ring::RingRL& ring, Size count, Size levels)
        : ring_(ring), ntt_size_(count), levels_(levels),
          tail_count_(count < 2*ring.n-1 ? 2*ring.n-1-count : 0),
          max_weight_(weight_bound(ring.n,ring.L)), points_(count),
          coefficients_((2*ring.n-1)*ring.W), tail_sum_(tail_count_*ring.W),
          tail_product_(tail_count_ ? (2*tail_count_-1)*ring.W : 0) {
        if (!count || count > 4096 || count < ring.n || 2*K%count ||
                levels >= 64 || (Word(1)<<levels) != count)
            throw std::invalid_argument("invalid Fermat transform geometry");
    }

    void square(fc_ring::Workspace& ws, Word* out, const Word* a) override {
        if (sum_weight_) throw std::logic_error("unfinished Fermat sum");
        if (tail_count_) {
            std::vector<Word> tail;
            read_tail(tail,a);
            add_tail(tail.data(),tail.data(),1,true);
        }
        forward(points_,a);
        for (auto& p : points_) square_point(p);
        inverse(points_,out,ws);
    }

    Rep to_fermat(const Word* a) const override {
        auto rep = std::make_unique<Spectrum>(this,ntt_size_);
        if (tail_count_) read_tail(rep->tail,a);
        forward(rep->data,a);
        for (auto& p : rep->data) canonicalize(p);
        return rep;
    }

    Word weight_limit() const override { return max_weight_; }

    bool try_add(const FermatSpectrum& a, const FermatSpectrum& b, Word weight) override {
        const auto* sa = dynamic_cast<const Spectrum*>(&a);
        const auto* sb = dynamic_cast<const Spectrum*>(&b);
        if (!sa || !sb || sa->owner != this || sb->owner != this)
            throw std::invalid_argument("Fermat snapshot belongs to another plan");
        if (weight > max_weight_ - sum_weight_) return false;
        if (weight) {
            if (tail_count_) add_tail(sa->tail.data(),sb->tail.data(),weight,!sum_weight_);
            for (Size i=0; i<ntt_size_; ++i)
                accumulate(points_[i],product_point(sa->data[i],sb->data[i]),weight,!sum_weight_);
            sum_weight_ += weight;
        }
        return true;
    }

    void finish(Word* out, fc_ring::Workspace& ws) override {
        if (sum_weight_) inverse(points_,out,ws);
        else ring_.set_zero(out);
        sum_weight_ = 0;
    }

    void mul(Word* out, const Word* a, const Word* b, fc_ring::Workspace& ws) override {
        if (sum_weight_) throw std::logic_error("unfinished Fermat sum");
        const auto fa = to_fermat(a);
        const auto fb = to_fermat(b);
        try_add(*fa,*fb,1);
        finish(out,ws);
    }
};
} // namespace fermat_detail
#endif

struct FermatGeometry {
    std::size_t count{}, levels{}, limbs{}, tail{};
};

// Size the plan without allocating it. An empty result leaves very large
// operands to the general CRT or truncated coefficient kernels.
inline FermatGeometry fermat_geometry(const fc_ring::RingRL& ring) {
    using Size = std::size_t;
    if (ring.n > 2048 || ring.L > 2047) return {};
    Size count = 1, levels = 0;
    while (count < 2*ring.n-1) { count *= 2; ++levels; }
    const Size shorter = count/2;
    if (shorter >= ring.n && (2*ring.n-1)-shorter <= shorter/4) {
        count = shorter;
        --levels;
    }
    Size K = std::max<Size>(64,count/2);
    Size log_n = 0;
    for (Size i = ring.n-1; i; i >>= 1) ++log_n;
    while (K < 2*ring.L+log_n) K *= 2;
    if (K > 4096) return {};
    return {count, levels, K/64, count < 2*ring.n-1 ? 2*ring.n-1-count : 0};
}

inline std::unique_ptr<FermatProduct> make_fermat_product(const fc_ring::RingRL& ring) {
#if defined(__SIZEOF_INT128__)
    const FermatGeometry g = fermat_geometry(ring);
    const auto count = g.count, levels = g.levels;
    switch (g.limbs) {
    case 1: return std::make_unique<fermat_detail::Transform<1>>(ring,count,levels);
    case 2: return std::make_unique<fermat_detail::Transform<2>>(ring,count,levels);
    case 4: return std::make_unique<fermat_detail::Transform<4>>(ring,count,levels);
    case 8: return std::make_unique<fermat_detail::Transform<8>>(ring,count,levels);
    case 16: return std::make_unique<fermat_detail::Transform<16>>(ring,count,levels);
    case 32: return std::make_unique<fermat_detail::Transform<32>>(ring,count,levels);
    case 64: return std::make_unique<fermat_detail::Transform<64>>(ring,count,levels);
    default: return nullptr;
    }
#else
    (void)ring;
    return nullptr;
#endif
}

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
