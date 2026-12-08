#ifndef FOLDED_CARRIES_TEICHMULLER_NEWTON_HPP
#define FOLDED_CARRIES_TEICHMULLER_NEWTON_HPP

#include "ring_rl.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <vector>

namespace fc_teich {

// For L much larger than n, solve F(y)=y^(2^n)-y=0 by Newton doubling.
// A nonzero Teichmüller seed correct modulo 2^k has y^(2^n-1)=1 mod 2^k,
// hence F'(y)=2^n-1 mod 2^k. The inverse derivative is a BASE-ring scalar.
class NewtonLift {
    using Word = std::uint64_t;
    using Size = std::size_t;

    struct Stage {
        // The last stage borrows the orbit's full-precision ring and scratch.
        std::unique_ptr<fc_ring::RingRL> owned_ring;
        std::unique_ptr<fc_ring::Workspace> owned_workspace;
        fc_ring::RingRL& ring;
        fc_ring::Workspace& workspace;
        std::vector<Word> factor;

        Stage(Size k, Size target, fc_ring::RingRL& full, fc_ring::Workspace& ws,
              const int* lower, Size lower_count)
            : owned_ring(target == full.L ? nullptr :
                         std::make_unique<fc_ring::RingRL>(full.n, target, lower, lower_count)),
              owned_workspace(owned_ring ? std::make_unique<fc_ring::Workspace>(*owned_ring) : nullptr),
              ring(owned_ring ? *owned_ring : full),
              workspace(owned_workspace ? *owned_workspace : ws),
              factor((target - k + 63) / 64, 0) {
            // (1-2^n)^-1 = 1 + 2^n + 2^(2n) + ... . Bits at or above
            // target-k vanish when multiplied by the k-bit-divisible residual.
            for (Size bit = 0; bit < target - k; bit += full.n)
                factor[bit/64] |= Word(1) << (bit%64);
        }
    };

    Size seed_width_;
    std::vector<Stage> stages_;
    std::vector<Word> residual_;

public:
    static bool selected(Size n, Size L) {
        // At very small degrees the scalar correction costs as much as several
        // direct squares. Measured crossovers are recorded in the API guide.
        return n > 1 && (L-1)/n >= (n < 25 ? 6u : 4u);
    }
    static Size seed_precision(Size n, Size L) {
        return selected(n, L) ? n+1 : L;
    }

    NewtonLift(fc_ring::RingRL& full, fc_ring::Workspace& ws,
               const int* lower, Size lower_count)
        : seed_width_((seed_precision(full.n, full.L)+63)/64), residual_(full.words) {
        Size k = seed_precision(full.n, full.L);
        while (k < full.L) {
            const Size target = k + std::min(k, full.L-k);
            stages_.emplace_back(k, target, full, ws, lower, lower_count);
            k = target;
        }
    }

    // out initially contains the compact seed at seed_precision, and has
    // capacity for the final n*W words. Every intermediate is canonical.
    void lift(Word* out) {
        Size width = seed_width_;
        for (Stage& stage : stages_) {
            auto& ring = stage.ring;
            fc_ring::repack_precision(out, ring.W, out, width, ring.n, ring.top_mask);
            Word* residual = residual_.data();
            ring.square(residual, out, stage.workspace);
            for (Size j = 1; j < ring.n; ++j)
                ring.square(residual, residual, stage.workspace);
            ring.sub(residual, residual, out);
            ring.mul_add_scalar_limbs(out, residual, stage.factor.data(), stage.factor.size());
            width = ring.W;
        }
    }
};

} // namespace fc_teich

#endif
