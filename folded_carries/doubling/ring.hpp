#pragma once
#include "kernels.hpp"

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace wd {

// A polynomial with constant slot zero, stored once per 2^j H. A scalar
// uses its ordinary ring value instead: its normalized coordinates are -s.
struct Elem {
    uint8_t scalar = 0;
    std::shared_ptr<Coeff> data;
    std::shared_ptr<Packed> binary;
    bool is_scalar() const { return !data && !binary; }
    const void* identity() const {
        return binary ? static_cast<const void*>(binary.get()) : data.get();
    }
    std::string_view bytes() const {
        if (binary) return {reinterpret_cast<const char*>(binary->data()),
                            binary->size()*sizeof(uint64_t)};
        return {reinterpret_cast<const char*>(data->data()),data->size()};
    }
};

class PeriodRing {
    Spectrum coset_, rep_;

    static size_t checked_prime(uint32_t n, uint32_t p, uint32_t t, uint32_t generator) {
        if (uint64_t(n)*t+1 != p || n < 5 || !(n & 1) || !t || (t & 1) ||
            p > (uint64_t(1)<<29) || !generator || generator >= p)
            throw std::invalid_argument("invalid Gaussian period dimensions");
        return p;
    }

    size_t shifted_index(size_t k, size_t shift) const {
        const size_t index = coset_[k];
        return (index < shift ? index+n : index) - shift;
    }

    static uint64_t low_mask(unsigned count) {
        return count == 64 ? ~uint64_t(0) : (uint64_t(1) << count)-1;
    }

    // Read up to one packed word. The requested range stays within [0,n).
    static uint64_t extract(const Packed& bits, size_t start, unsigned count) {
        unsigned bit = start%64;
        uint64_t value = bits[start/64] >> bit;
        if (bit+count>64) value |= bits[start/64+1] << (64-bit);
        return value & low_mask(count);
    }

    Elem canonical_binary(std::shared_ptr<Packed> packed) const {
        const auto& words = *packed;
        uint64_t pattern = (words[0]&1) ? ~uint64_t(0) : 0;
        unsigned tail = n%64;
        if (words.back() == (pattern & low_mask(tail ? tail : 64))
            && std::all_of(words.begin(),words.end()-1,[pattern](uint64_t w){return w==pattern;}))
            return scalar(pattern & 1);
        return {0,nullptr,std::move(packed)};
    }

public:
    const uint32_t n, p, t;
    NttPlan ntt;
    mutable std::atomic<uint64_t> aux_forward{0}, aux_inverse{0};

    PeriodRing(uint32_t degree, uint32_t prime, uint32_t type, uint32_t generator)
        : coset_(checked_prime(degree,prime,type,generator), degree), rep_(degree),
          n(degree), p(prime), t(type), ntt(prime) {
        uint32_t u = 1;
        for (size_t h = 0; h < t; ++h) {
            uint32_t k = u;
            for (size_t j = 0; j < n; ++j) {
                if (!k || coset_[k] != n)
                    throw std::invalid_argument("the supplied cosets do not partition the units");
                coset_[k] = static_cast<uint32_t>(j); // j < n < p <= 2^29
                if (!h) rep_[j] = k;
                k = uint64_t(2) * k % p;
            }
            u = uint64_t(u) * generator % p;
        }
        if (u != 1) throw std::invalid_argument("invalid period subgroup generator");
    }

    Elem scalar(unsigned c) const { return {uint8_t(c), nullptr, nullptr}; }

    Elem make(Coeff compact, unsigned mask) const {
        if (compact.size() != n) throw std::invalid_argument("incorrect compact coordinate count");
        if (mask==1) {
            auto bits = std::make_shared<Packed>();
            pack(compact,*bits);
            return canonical_binary(std::move(bits));
        }
        uint8_t v = compact[0];
        if (std::all_of(compact.begin()+1, compact.end(), [v](uint8_t k){ return k == v; }))
            return scalar((-unsigned(v)) & mask);
        return {0, std::make_shared<Coeff>(std::move(compact)), nullptr};
    }

    Coeff coordinates(const Elem& a, unsigned mask) const {
        if (a.is_scalar()) return Coeff(n, (-unsigned(a.scalar)) & mask);
        if (a.binary) {
            Coeff bytes;
            unpack(*a.binary,n,bytes);
            return bytes;
        }
        return *a.data;
    }

    Elem frob(const Elem& a, unsigned shift) const {
        if (a.is_scalar() || !(shift %= n)) return a;
        if (a.binary) {
            auto moved = std::make_shared<Packed>(a.binary->size());
            size_t start = n-shift;
            for (size_t i=0; i<moved->size(); ++i) {
                unsigned count = std::min<size_t>(64,n-64*i);
                unsigned first = std::min<size_t>(count,n-start);
                uint64_t w = extract(*a.binary,start,first);
                if (first<count) w |= extract(*a.binary,0,count-first) << first;
                (*moved)[i] = w;
                start += count;
                if (start>=n) start -= n;
            }
            return {0,nullptr,std::move(moved)};
        }
        auto moved = std::make_shared<Coeff>(n);
        std::rotate_copy(a.data->begin(), a.data->end()-shift, a.data->end(), moved->begin());
        return {0, std::move(moved), nullptr};
    }

    void expand(const Elem& a, unsigned shift, Coeff& out) const {
        out.resize(p);
        if (a.is_scalar()) {
            std::fill(out.begin(), out.end(), 0);
            out[0] = a.scalar;
            return;
        }
        out[0] = 0;
        shift %= n;
        if (a.binary) {
            const auto& bits = *a.binary;
            for (size_t k=1; k<p; ++k) {
                const size_t j = shifted_index(k,shift);
                out[k] = (bits[j/64] >> (j%64)) & 1;
            }
        } else {
            for (size_t k=1; k<p; ++k) out[k] = (*a.data)[shifted_index(k,shift)];
        }
    }

    // Only the even coefficients enter the half transform, so a cached
    // operand needs no expanded cyclic buffer or rotated copy.
    void forward(const Elem& a, unsigned shift, Spectrum& out) const {
        if (a.is_scalar()) throw std::invalid_argument("symmetric transform requires a nonscalar operand");
        shift %= n;
        if (a.binary) {
            const auto& bits = *a.binary;
            ntt.symmetric_forward_from([&](size_t k) {
                const size_t j = shifted_index(k,shift);
                return (bits[j/64] >> (j%64)) & 1;
            },out);
        } else {
            ntt.symmetric_forward_from([&](size_t k) {
                return (*a.data)[shifted_index(k,shift)];
            },out);
        }
    }

    // Assemble raw cyclic bits directly for PCLMUL.
    void expand_packed(const Elem& a, unsigned shift, Packed& out) const {
        if (!a.binary) {
            Coeff cyclic;
            expand(a,shift,cyclic);
            pack(cyclic,out);
            return;
        }
        shift %= n;
        const auto& bits = *a.binary;
        out.assign((size_t(p)+63)/64,0);
        for (size_t word=0;word<out.size();++word) {
            uint64_t w=0;
            const size_t start=64*word, count=std::min<size_t>(64,p-start);
            for (size_t j=(start==0);j<count;++j) {
                const size_t src=shifted_index(start+j,shift);
                w |= ((bits[src/64]>>(src%64)) & 1) << j;
            }
            out[word]=w;
        }
    }

    Elem compress_packed(const Packed& cyclic) const {
        auto out = std::make_shared<Packed>((size_t(n)+63)/64);
        uint64_t origin = cyclic[0]&1;
        for (size_t word=0;word<out->size();++word) {
            uint64_t w=0;
            const size_t start=64*word, count=std::min<size_t>(64,n-start);
            for (size_t j=0;j<count;++j) {
                const size_t k = rep_[start+j];
                w |= ((cyclic[k/64] >> (k%64)) & 1) << j;
            }
            (*out)[word]=origin ? (w ^ low_mask(count)) : w;
        }
        auto result = canonical_binary(std::move(out));
        if (result.is_scalar()) {
            uint64_t nonzero = origin ^ result.scalar;
            uint64_t pattern = -nonzero;
            for (size_t i=0;i<cyclic.size();++i) {
                unsigned count=std::min<size_t>(64,p-64*i);
                uint64_t expected=pattern & low_mask(count);
                if(!i) expected=(expected & ~uint64_t(1))|origin;
                if (cyclic[i]!=expected) throw std::logic_error("nonconstant packed scalar projection");
            }
        }
        return result;
    }

    Elem compress(const Coeff& cyclic, unsigned mask) const {
        Coeff compact(n);
        unsigned origin = cyclic[0];
        for (size_t j = 0; j < n; ++j)
            compact[j] = (unsigned(cyclic[rep_[j]]) - origin) & mask;
        auto result = make(std::move(compact), mask);
        if (result.is_scalar()) {
            const unsigned expected = (origin-result.scalar) & mask;
            if (!std::all_of(cyclic.begin()+1, cyclic.end(),
                             [=](uint8_t k){ return (k & mask) == expected; }))
                throw std::logic_error("nonconstant cyclic slots in scalar projection");
        }
        return result;
    }

    Elem scale(const Elem& a, unsigned k, unsigned mask) const {
        k &= mask;
        if (!k || a.is_scalar()) return scalar(k * a.scalar & mask);
        if (k == 1) return a;
        if (a.binary) {
            auto values = coordinates(a,mask);
            for (auto& v : values) v = k*v & mask;
            return make(std::move(values),mask);
        }
        Coeff values(n);
        for (size_t j = 0; j < n; ++j) values[j] = k * (*a.data)[j] & mask;
        return make(std::move(values), mask);
    }

    void add_scaled(Elem& dst, const Elem& src, unsigned k, unsigned mask) const {
        if (!(k &= mask) || (src.is_scalar() && !src.scalar)) return;
        if (dst.is_scalar() && src.is_scalar()) {
            dst.scalar = (dst.scalar + k * src.scalar) & mask;
            return;
        }
        if (dst.is_scalar() && !dst.scalar) {
            dst = scale(src, k, mask);
            return;
        }
        if (mask==1) {
            if (dst.is_scalar()) {
                dst.binary=std::make_shared<Packed>((size_t(n)+63)/64,-uint64_t(dst.scalar));
                dst.scalar=0;
            } else if (!dst.binary.unique()) dst.binary=std::make_shared<Packed>(*dst.binary);
            auto& bits=*dst.binary;
            if (src.is_scalar()) {
                for (auto& w:bits) w=~w;
            } else {
                for (size_t i=0;i<bits.size();++i) bits[i]^=(*src.binary)[i];
            }
            if (n%64) bits.back() &= low_mask(n%64);
            dst=canonical_binary(std::move(dst.binary));
            return;
        }
        if (dst.is_scalar())
            dst.data = std::make_shared<Coeff>(n, (-unsigned(dst.scalar)) & mask);
        else if (!dst.data.unique())
            dst.data = std::make_shared<Coeff>(*dst.data);
        auto& values = *dst.data;
        if (src.is_scalar()) {
            unsigned offset = -unsigned(src.scalar) * k;
            for (auto& v : values) v = (v + offset) & mask;
        } else {
            for (size_t j = 0; j < n; ++j)
                values[j] = (values[j] + k * (*src.data)[j]) & mask;
        }
        // Sums can collapse to scalars, including the final trace.
        uint8_t v = values[0];
        if (std::all_of(values.begin()+1, values.end(), [v](uint8_t x){ return x == v; }))
            dst = scalar((-unsigned(v)) & mask);
    }

    Elem add(const Elem& a, const Elem& b, unsigned mask) const {
        Elem dst = a;
        add_scaled(dst, b, 1, mask);
        return dst;
    }

    Elem multiply(const Elem& a, const Elem& b, unsigned mask, bool packed_binary=false) const {
        if (a.is_scalar()) return scale(b, a.scalar, mask);
        if (b.is_scalar()) return scale(a, b.scalar, mask);
        Coeff x, y;
        expand(a, 0, x);
        const bool square = a.identity() == b.identity();
        if (!square) expand(b, 0, y);
        const auto& rhs = square ? x : y;
        Coeff product(p, 0);
        // The period generator and small recipe prefixes often have just
        // t nonzero slots. Bound direct work at large p.
        const auto sparsity = [](const Coeff& v) {
            return std::count_if(v.begin(), v.end(), [](uint8_t k){ return k != 0; });
        };
        auto nx = sparsity(x), ny = square ? nx : sparsity(rhs);
        if (p <= 64 || std::min(nx,ny) <= 12) {
            const auto& small = nx <= ny ? x : rhs;
            const auto& dense = nx <= ny ? rhs : x;
            for (size_t i = 0; i < p; ++i) {
                uint32_t w = small[i];
                if (!w) continue;
                for (size_t j = 0; j < p-i; ++j) product[i+j] += w * dense[j];
                for (size_t j = p-i; j < p; ++j) product[i+j-p] += w * dense[j];
            }
        } else if (packed_binary && mask == 1) {
            Packed left, right, out, scratch;
            pack(x,left);
            if (!square) pack(rhs,right);
            packed_mac(out,left,square ? left : right,p,scratch);
            return compress_packed(out);
        } else {
            Spectrum left, right;
            ntt.symmetric_forward(x, left);
            if (!square) ntt.symmetric_forward(rhs, right);
            ntt.symmetric_mac(left, left, square ? left : right, true);
            ntt.symmetric_inverse_add(left, product, mask);
            aux_forward += square ? 1 : 2;
            ++aux_inverse;
        }
        return compress(product, mask);
    }

    Elem lift(const Elem& bits) const {
        if (bits.is_scalar()) return bits;
        auto shifted = frob(bits, n-2);
        auto squared = multiply(shifted, shifted, 7);
        return multiply(squared, squared, 7);
    }

    std::pair<Coeff,Coeff> covariance(const Coeff& a, const Coeff& b, const Coeff& c) const {
        auto multiplier = make(c, 1);
        if (multiplier.is_scalar() && !multiplier.scalar)
            throw std::invalid_argument("covariance requires nonzero c");
        auto cube = multiply(multiplier, frob(multiplier, 1), 1);
        auto power = multiply(cube, frob(multiplier, (n-1)/2), 1);
        return {coordinates(multiply(make(a, 1), power, 1), 1),
                coordinates(multiply(make(b, 1), multiplier, 1), 1)};
    }
};
} // namespace wd
