#ifndef FOLDED_CARRIES_CARRY_CONTRACT_WIDE_HPP
#define FOLDED_CARRIES_CARRY_CONTRACT_WIDE_HPP

#include "ring_rl.hpp"
#include "eval_slot_powers_wide.hpp"

#include <numeric>
#include <optional>

struct Edge {
    std::uint32_t src, dst, power, factor;
};

namespace fc_contract {
using U = std::uint64_t;
using Size = std::size_t;
using fc_ring::RingRL;
using fc_ring::Workspace;
using fc_ring::NttRep;
using fc_ring::NttSum;

struct Slice {
    bool first, last;
    Size sources, destinations, count, offset, num, edge_begin;
};

struct Cursor {
    bool first = true;
    Size sources = 1, edge_begin = 0;

    Slice take(const int* d, Size moments, Size max_rows, bool has_data) {
        if (bool(d[0]) != first || d[2] < 0 || d[3] < 0 || d[4] < 0 || d[5] < 0 ||
                (d[3] && !has_data) || Size(d[4])+Size(d[5]) > max_rows)
            throw std::invalid_argument("invalid carry graph descriptor");
        const bool last = d[1] != 0;
        const Size dests = last ? moments : Size(d[2]);
        Slice s{first,last,sources,dests,Size(d[3]),Size(d[4]),Size(d[5]),edge_begin};
        first = last;
        sources = last ? 1 : dests;
        edge_begin += s.count;
        return s;
    }

    void finish() const {
        if (!first) throw std::invalid_argument("unterminated carry path");
    }
};

// Source and destination indices are local to one slice. On the last
// slice destinations are shared moments, so d[2] is immaterial.
struct Graph {
    std::vector<Slice> slices;
    Size path_length = 0;
    bool uniform = true;
    Graph(int layers, const int* desc, Size moments, Size max_rows, bool has_data) {
        Cursor cursor;
        Size slot = 0;
        slices.reserve(layers);
        for (int i = 0; i < layers; ++i) {
            auto s = cursor.take(desc+Size(i)*6,moments,max_rows,has_data);
            slices.push_back(s);
            if (path_length && (slot >= path_length || slices[slot].offset != s.offset ||
                    slices[slot].num != s.num)) uniform = false;
            ++slot;
            if (s.last) {
                if (!path_length) path_length = slot;
                else if (path_length != slot) uniform = false;
                slot = 0;
            }
        }
        cursor.finish();
    }
};

inline void check_edge(const Slice& s, const Edge& e) {
    if (e.src >= s.sources || e.dst >= s.destinations || e.power >= s.num)
        throw std::invalid_argument("carry edge outside slice");
}

template<class T>
T load(const U* p) {
    if constexpr (sizeof(T) == sizeof(U)) return *p;
    else return T(p[0]) | (T(p[1]) << 64);
}

// Three half-size convolutions replace four for a dense pair of equal length.
// Split after floor(n/2); when n is odd the shorter low half is zero-extended
// in the sums. All additions and subtractions take place modulo 2^64 or 2^128.
template<class T>
void balanced_product(T* out, const T* a, const T* b, Size n, T* scratch) {
    if (n <= 16) {
        std::fill_n(out,2*n-1,T(0));
        for (Size i = 0; i < n; ++i) {
            const T x = a[i];
            for (Size j = 0; j < n; ++j) out[i+j] += x*b[j];
        }
        return;
    }
    const Size lo = n/2, hi = n-lo;
    T* sa = scratch;
    T* sb = sa+hi;
    T* cross = sb+hi;
    T* child = cross+2*hi-1;
    balanced_product(out,a,b,lo,child);
    out[2*lo-1] = 0;
    balanced_product(out+2*lo,a+lo,b+lo,hi,child);
    for (Size i = 0; i < lo; ++i) {
        sa[i] = a[i]+a[lo+i];
        sb[i] = b[i]+b[lo+i];
    }
    if (lo != hi) { sa[lo] = a[2*lo]; sb[lo] = b[2*lo]; }
    balanced_product(cross,sa,sb,hi,child);
    for (Size i = 0; i < 2*lo-1; ++i) cross[i] -= out[i];
    for (Size i = 0; i < 2*hi-1; ++i) cross[i] -= out[2*lo+i];
    for (Size i = 0; i < 2*hi-1; ++i) out[lo+i] += cross[i];
}

// Direct word arithmetic is intentionally allowed to wrap at 64 or 128 bits.
// Its projection to L bits is a ring homomorphism. Mask degree tests and the
// final output, avoiding coefficient normalization in the multiply/add loops.
template<class T>
void direct(Size n, Size physical_n, int precision, Size moments, int layers, const int* desc,
            const int* lower, int lower_count, const Edge* edges, Size factor_W,
            const U* packed, const U* factors, U* out) {
    const Size W = sizeof(T)/sizeof(U), stride = physical_n*W;
    const T mask = ~T(0) >> (64*W-precision);
    std::vector<T> result, prev, next;
    T* sums;
    if constexpr (sizeof(T) == sizeof(U)) {
        sums = out;
        std::fill_n(out,moments*stride,U(0));
    } else {
        result.resize(fc_ring::detail::checked_product(moments,n));
        sums = result.data();
    }
    constexpr Size base_case = 16;
    std::vector<T> tmp(n > 1 ? 2*n-1 : 0), decoded, scratch(n > base_case ? 5*n : 0);
    const Size unknown = Size(-1), max_rows = std::vector<U>().max_size()/stride;
    std::vector<Size> power_degree, src_degree;
    const T unit = 1;
    Cursor cursor;
    for (int layer = 0; layer < layers; ++layer) {
        const auto s = cursor.take(desc+Size(layer)*6,moments,max_rows,edges && factors && packed);
        const Size end = s.offset+s.num;
        if (n > 1 && end > power_degree.size()) {
            power_degree.resize(end, unknown);
            if constexpr (sizeof(T) != sizeof(U)) decoded.resize(end*n);
        }
        // A first slice has one source of known degree zero. Its only
        // coefficient can be read from unit without allocating n words.
        const T* sources = s.first ? &unit : prev.data();
        if (!s.last) next.assign(fc_ring::detail::checked_product(s.destinations,n),0);
        T* dst = s.last ? sums : next.data();
        const Size dst_stride = s.last && sizeof(T) == sizeof(U) ? physical_n : n;
        if (n > 1) src_degree.assign(s.sources, s.first ? Size(1) : unknown);
        for (Size ei = 0; ei < s.count; ++ei) {
            const Edge& e = edges[s.edge_begin+ei];
            check_edge(s,e);
            const U* fptr = factors+Size(e.factor)*factor_W;
            T f = fptr[0];
            if constexpr (sizeof(T) != sizeof(U)) {
                if (factor_W >= 2) f |= T(fptr[1]) << 64;
            }
            if (!f) continue;
            const Size id = s.offset+e.power;
            const T* a = sources+Size(e.src)*n;
            T* c = dst+Size(e.dst)*dst_stride;
            if (n == 1) {
                c[0] += a[0]*load<T>(packed+id*stride)*f;
                continue;
            }
            const T* b;
            if constexpr (sizeof(T) == sizeof(U)) b = packed+id*stride;
            else b = decoded.data()+id*n;
            Size& na = src_degree[e.src];
            if (na == unknown) {
                na = n;
                while (na && !(a[na-1] & mask)) --na;
            }
            if (!na) continue;
            Size& nb = power_degree[id];
            if (nb == unknown) {
                if constexpr (sizeof(T) != sizeof(U)) {
                    for (Size j = 0; j < n; ++j)
                        decoded[id*n+j] = load<T>(packed+id*stride+j*W);
                }
                nb = n;
                while (nb && !(b[nb-1] & mask)) --nb;
            }
            if (!nb) continue;
            if (nb == 1) {
                T t = b[0]*f;
                for (Size i = 0; i < na; ++i) c[i] += a[i]*t;
            } else if (na == 1) {
                T t = a[0]*f;
                for (Size j = 0; j < nb; ++j) c[j] += b[j]*t;
            } else {
                const Size used = na+nb-1;
                if (na == nb && na > base_case) {
                    balanced_product(tmp.data(),a,b,na,scratch.data());
                } else {
                    std::fill_n(tmp.data(),used,T(0));
                    for (Size i = 0; i < na; ++i) {
                        T ai = a[i];
                        if (ai) {
                            for (Size j = 0; j < nb; ++j) tmp[i+j] += ai*b[j];
                        }
                    }
                }
                for (Size i = used; i-- > n;)
                    for (int j = 0; j < lower_count; ++j) tmp[i-n+lower[j]] -= tmp[i];
                for (Size i = 0; i < std::min(n,used); ++i) c[i] += tmp[i]*f;
            }
        }
        if (!s.last) prev.swap(next);
    }
    cursor.finish();
    if constexpr (sizeof(T) == sizeof(U)) {
        if (mask != ~T(0))
            for (Size k = 0; k < moments; ++k)
                for (Size i = 0; i < n; ++i) out[k*stride+i] &= mask;
        return;
    }
    if (physical_n != n) std::fill_n(out,moments*stride,U(0));
    for (Size k = 0; k < moments; ++k) {
        for (Size i = 0; i < n; ++i) {
            const T x = result[k*n+i] & mask;
            out[k*stride+i*W] = U(x);
            if constexpr (sizeof(T) != sizeof(U)) out[k*stride+i*W+1] = U(x >> 64);
        }
    }
}

struct Entry {
    std::ptrdiff_t degree = -2;
    std::optional<NttRep> spectrum;
};

// Metadata and transforms are populated only on first use. A power bank is
// shared by all starts at a uniform slot. A state bank lasts just one slice.
struct Bank {
    const U* base;
    Size stride;
    std::vector<Entry> entries;
    const U* at(Size i) const { return base+i*stride; }
    std::ptrdiff_t degree(Size i, const RingRL& r) {
        auto& d = entries[i].degree;
        if (d == -2) d = r.poly_degree(at(i));
        return d;
    }
    const NttRep& spectrum(Size i, const RingRL& r, Workspace& ws) {
        auto& rep = entries[i].spectrum;
        if (!rep) r.to_ntt(rep.emplace(r), at(i), ws);
        return *rep;
    }
};

inline Size significant(const U* p, Size len) {
    while (len && !p[len-1]) --len;
    return len;
}

class Runner {
    const RingRL& r;
    Workspace ws;
    const Size moment_count, stride, factor_W, factor_len;
    const U* factors;
    const U* packed;
    const Edge* edges;
    const int mode;
    std::vector<U> product, scalar_product, next;
    std::optional<NttSum> sum;

    void scale(U* dst, const U* a, const U* f, Size len) const {
        if (len == 1) {
            if (f[0] == 1) r.add_inplace(dst,a);
            else r.mul_add_scalar_u64(dst,a,f[0]);
        } else r.mul_add_scalar_limbs(dst,a,f,len);
    }

    // Apply (s*f) as a single coefficient multiplier. Only the low W limbs
    // affect the ring. A short multiplier is kept short for the scaling pass.
    void scalar_edge(U* dst, const U* a, const U* s, const U* f, Size flen) {
        if (flen == 1 && f[0] == 1) { scale(dst,a,s,significant(s,r.W)); return; }
        const Size slen = significant(s,r.W);
        if (slen == 1 && s[0] == 1) { scale(dst,a,f,flen); return; }
        const Size total = std::min(r.W, slen+flen);
        std::fill_n(scalar_product.data(),total,U(0));
        for (Size i = 0; i < flen; ++i) {
            U carry = 0;
            const Size stop = std::min(slen,r.W-i);
            for (Size j = 0; j < stop; ++j)
                scalar_product[i+j] = fc_ring::detail::mac_word(f[i],s[j],scalar_product[i+j],carry);
            if (i+stop < r.W) scalar_product[i+stop] = carry;
        }
        scale(dst,a,scalar_product.data(),significant(scalar_product.data(),total));
    }

    struct Term {
        const NttRep* state;
        const NttRep* power;
        const U* factor;
        Size len;
    };
    std::vector<Term> terms;

    void add_single(U* dst, const Term& t) {
        if (t.len == 1) r.mul_add_from_ntt_u64(dst,*t.state,*t.power,t.factor[0],ws);
        else r.mul_add_from_ntt_limbs(dst,*t.state,*t.power,t.factor,t.len,ws);
    }

    // f_i = common * w_i. The CRT only reconstructs the sum with integer
    // weights w_i. Apply common in the quotient ring after the inverse.
    // Comparing limits by division avoids overflow even for full-width f_i.
    void finish_destination(U* dst) {
        if (terms.size() > 1) {
            std::sort(terms.begin(),terms.end(),[](const Term& a, const Term& b) {
                if (a.len != b.len) return a.len < b.len;
                for (Size i = a.len; i--;) {
                    if (a.factor[i] != b.factor[i]) return a.factor[i] < b.factor[i];
                }
                return false;
            });
        }
        const U cap = r.ntt_weight_limit();
        for (Size i = 0; i < terms.size();) {
            const auto& first = terms[i];
            U weight = 1, common = first.factor[0];
            Size end = i+1;
            while (end < terms.size() && terms[end].len == first.len && weight < cap) {
                const U* f = terms[end].factor;
                if (first.len > 1) {
                    if (!std::equal(f,f+first.len,first.factor)) break;
                    ++weight;
                } else {
                    const U g = std::gcd(common,f[0]);
                    const U w = f[0]/g, scale = common/g;
                    if (w > cap || weight > (cap-w)/scale) break;
                    weight = weight*scale+w;
                    common = g;
                }
                ++end;
            }
            if (end == i+1) {
                add_single(dst,first);
            } else {
                if (!sum) sum.emplace(r);
                for (Size j = i; j < end; ++j) {
                    const auto& t = terms[j];
                    U w = first.len == 1 ? t.factor[0]/common : 1;
                    if (!r.try_add_ntt(*sum,*t.state,*t.power,w))
                        throw std::logic_error("CRT weight exceeds group bound");
                }
                r.add_ntt_sum(dst,*sum,ws,first.len == 1 ? &common : first.factor,first.len);
            }
            i = end;
        }
        terms.clear();
    }

    void edge(const Edge& e, Bank& prev, Bank& local, U* dst, bool collect) {
        const U* f = factors+Size(e.factor)*factor_W;
        const Size len = factor_W == 1 ? Size(f[0] != 0) : significant(f,factor_len);
        if (!len) return;
        const U* a = prev.at(e.src);
        const U* b = local.at(e.power);
        if (mode == 2) {
            if (len == 1) r.mul_add_u64(dst,a,b,f[0],ws);
            else r.mul_add_limbs(dst,a,b,f,len,ws);
            return;
        }
        const auto da = prev.degree(e.src,r), db = local.degree(e.power,r);
        if (da < 0 || db < 0) return;
        if (db == 0) { scalar_edge(dst,a,b,f,len); return; }
        if (da == 0) { scalar_edge(dst,b,a,f,len); return; }
        if (mode < 3 && r.direct_product(Size(da)+1, Size(db)+1)) {
            r.mul_deg(product.data(),a,b,db,ws);
            scale(dst,product.data(),f,len);
            return;
        }
        const auto& sa = prev.spectrum(e.src,r,ws);
        const auto& sb = local.spectrum(e.power,r,ws);
        const Term t{&sa,&sb,f,len};
        if (collect) terms.push_back(t);
        else add_single(dst,t);
    }

    Bank powers(const Slice& s) const {
        return {packed ? packed+s.offset*stride : nullptr, stride, std::vector<Entry>(s.num)};
    }

    void slice(const Slice& s, Bank& local, std::vector<U>& state, U* moments) {
        if (s.first) { state.resize(r.words); r.set_one(state.data()); }
        if (!s.last) next.assign(fc_ring::detail::checked_product(s.destinations,r.words),0);
        U* dst = s.last ? moments : next.data();
        Bank prev{state.data(), r.words, std::vector<Entry>(s.sources)};
        const bool collect = (mode == 3 || (mode == 0 && !r.direct_product(r.n,r.n))) &&
                             r.ntt_weight_limit() > 1 && s.count > 1;
        if (collect) {
            // Visit the incoming edges of each destination consecutively, so
            // the entire slice needs only one pending spectral sum buffer.
            std::vector<Size> ends(s.destinations), order(s.count);
            for (Size i = 0; i < s.count; ++i) {
                const Edge& e = edges[s.edge_begin+i];
                check_edge(s,e);
                ++ends[e.dst];
            }
            for (Size i = 1; i < ends.size(); ++i) ends[i] += ends[i-1];
            for (Size i = s.count; i--;) order[--ends[edges[s.edge_begin+i].dst]] = i;
            for (Size d = 0; d < s.destinations; ++d) {
                U* row = dst+d*r.words;
                const Size end = d+1 < s.destinations ? ends[d+1] : s.count;
                for (Size j = ends[d]; j < end; ++j)
                    edge(edges[s.edge_begin+order[j]],prev,local,row,end-ends[d] > 1);
                if (!terms.empty()) finish_destination(row);
            }
        } else {
            for (Size j = 0; j < s.count; ++j) {
                const Edge& e = edges[s.edge_begin+j];
                check_edge(s,e);
                edge(e,prev,local,dst+Size(e.dst)*r.words,false);
            }
        }
        if (!s.last) next.swap(state);
    }

public:
    Runner(const RingRL& ring, Size moments, Size physical_stride, Size fw,
           const U* f, const U* p, const Edge* e, int m)
        : r(ring), ws(r), moment_count(moments), stride(physical_stride),
          factor_W(fw), factor_len(std::min(r.W,fw)), factors(f), packed(p), edges(e), mode(m),
          product(r.words), scalar_product(r.W) {}

    void run(const Graph& graph, U* out) {
        U* moments = out;
        std::vector<U> scalar_moments;
        const Size output_words = fc_ring::detail::checked_product(moment_count,stride);
        std::fill_n(out,output_words,U(0));
        if (stride != r.words) {
            scalar_moments.resize(moment_count*r.words);
            moments = scalar_moments.data();
        }
        if (!graph.slices.empty() && graph.uniform && mode != 2 &&
                (mode >= 3 || !r.direct_product(r.n,r.n))) {
            const Size h = graph.path_length, starts = graph.slices.size()/h;
            std::vector<std::vector<U>> states(starts);
            for (Size i = 0; i < h; ++i) {
                Bank local = powers(graph.slices[i]);
                for (Size s = 0; s < starts; ++s)
                    slice(graph.slices[s*h+i],local,states[s],moments);
            }
        } else {
            std::vector<U> state;
            for (const auto& s : graph.slices) {
                Bank local = powers(s);
                slice(s,local,state,moments);
            }
        }
        if (stride != r.words) {
            for (Size j = 0; j < moment_count; ++j)
                std::copy_n(moments+j*r.words,r.words,out+j*stride);
        }
    }
};

} // namespace fc_contract

extern "C" [[gnu::used]] inline int carry_run_wide_mode(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int factor_W, const std::uint64_t* factors,
        const std::uint64_t* local_powers, std::uint64_t* out_moments, int scalar, int mode) {
    using namespace fc_contract;
    try {
        if (n <= 0 || J < 0 || L <= 0 || lower_count < 0 || layers < 0 || factor_W <= 0 ||
            (layers && !desc) || !out_moments || mode < 0 || mode > 4) return -1;
        const Size moments = Size(J)+1;
        const Size degree = scalar ? 1 : Size(n);
        const Size W = (Size(L)+63)/64;
        const Size stride = fc_ring::detail::checked_product(Size(n),W);
        const Size max_rows = std::vector<U>().max_size()/stride;
        if (moments > max_rows) return -1;
        auto run_direct = [&] {
            if (W == 1) direct<U>(degree,n,L,moments,layers,desc,lower,lower_count,edges,factor_W,
                                  local_powers,factors,out_moments);
            else direct<unsigned __int128>(degree,n,L,moments,layers,desc,lower,lower_count,edges,
                                          factor_W,local_powers,factors,out_moments);
        };
        // A scalar or at most 32 short coefficients needs no transform geometry.
        if (mode < 2 && W <= 2 && degree <= 32) {
            if (!scalar) {
                if (lower_count > n || (lower_count && !lower)) return -1;
                std::uint32_t seen = 0;
                for (int k = 0; k < lower_count; ++k) {
                    const int j = lower[k];
                    if (j < 0 || j >= n || (seen & (std::uint32_t(1) << j))) return -1;
                    seen |= std::uint32_t(1) << j;
                }
            }
            run_direct();
            return 0;
        }
        const RingRL r(scalar ? 1 : n,L,scalar ? nullptr : lower,scalar ? 0 : lower_count,mode == 0 || mode == 3);
        if (mode < 2 && W <= 2 && r.direct_product(degree,degree)) {
            run_direct();
        } else {
            const Graph graph(layers,desc,moments,max_rows,edges && factors && local_powers);
            Runner run(r,moments,stride,factor_W,factors,local_powers,edges,mode);
            run.run(graph,out_moments);
        }
        return 0;
    } catch (...) { return -1; }
}

extern "C" [[gnu::used]] inline int carry_run_wide(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int factor_W, const std::uint64_t* factors,
        const std::uint64_t* local_powers, std::uint64_t* out_moments, int scalar) {
    return carry_run_wide_mode(n,J,L,lower_count,lower,layers,desc,edges,factor_W,
                               factors,local_powers,out_moments,scalar,0);
}

#endif
