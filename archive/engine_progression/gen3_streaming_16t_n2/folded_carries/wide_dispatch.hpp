#ifndef FOLDED_CARRIES_WIDE_DISPATCH_HPP
#define FOLDED_CARRIES_WIDE_DISPATCH_HPP

#include "teichmuller_fermat.hpp"

namespace fc_wide {

enum class Backend { karatsuba, fermat, legacy };

inline double karatsuba_work(std::size_t n, std::size_t w) {
    // Three half-size products per level, each leaf doing a triangular
    // coefficient MAC. The fixed 3/4/8 kernels have lower instruction cost.
    double rows = double(n), leaves = 1;
    const double leaf = w <= 4 ? 12.0 : 8.0;
    while (rows > leaf) { rows *= 0.5; leaves *= 3; }
    const double unit = (w == 3 || w == 4 || w == 8) ? 1.575 : (w <= 6 ? 2.5 : 1.875);
    return leaves * rows * rows * double(w) * (double(w)+1) * 0.5 * unit;
}

// Cost comparisons only. Transform capacity, coefficient masks, and arithmetic
// bounds are enforced by the backend, independently of floating-point tuning.
// The constants fit dense product timings on the 2950X. The cached model
// amortizes source/power transforms and inverses across a destination batch.
inline Backend choose_product(const fc_ring::RingRL& ring, bool cached = false) {
    if (ring.W <= 2 || ring.n <= 1) return Backend::legacy;
#if defined(__SIZEOF_INT128__)
    const double kw = karatsuba_work(ring.n,ring.W);
    std::size_t levels = 0;
    for (std::size_t axis = ring.ntt_length(); axis > 1; axis >>= 1) ++levels;
    const double cw = double(ring.ntt_words())*(double(levels)+1)*(cached ? 1.35 : 2.8);
    const auto g = fc_teich::fermat_geometry(ring);
    if (g.count) {
        const double unit = g.limbs <= 8 ? 2.7 : (g.limbs <= 32 ? 2.45 : 2.25);
        const double fw = unit*double(g.count)*double(g.limbs)*
            ((cached ? 1.25 : 3.0)*double(g.levels) + 0.8*double(g.limbs))
            + 0.7*karatsuba_work(g.tail,ring.W);
        if (fw < kw && fw < cw) return Backend::fermat;
    }
    return kw <= cw ? Backend::karatsuba : Backend::legacy;
#else
    (void)cached;
    return Backend::legacy;
#endif
}

} // namespace fc_wide
#endif
