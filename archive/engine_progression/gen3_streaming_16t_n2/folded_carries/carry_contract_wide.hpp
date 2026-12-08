#ifndef FOLDED_CARRIES_CARRY_CONTRACT_WIDE_HPP
#define FOLDED_CARRIES_CARRY_CONTRACT_WIDE_HPP

#include "ring_rl.hpp"
#include "eval_slot_powers_wide.hpp"
#include "carry_precision.hpp"
#include "welch_edges.hpp"
#include "slot_workers.hpp"
#include "narrow_product.hpp"
#include "narrow_state.hpp"
#include "wide_dispatch.hpp"

#include <chrono>
#include <numeric>
#include <optional>

namespace fc_contract {
using U = std::uint64_t;
using Size = std::size_t;
using fc_ring::RingRL;
using fc_ring::Workspace;
using fc_ring::NttRep;
using fc_ring::NttSum;

struct Slice {
    bool first, last, compressed;
    Size sources, destinations, count, offset, num, edge_begin;
    Edge edge(const Edge* data, Size j) const {
        if (compressed)
            return reinterpret_cast<const welch::EdgeTable*>(data)->at(edge_begin,j);
        return data[edge_begin+j];
    }
};

struct Cursor {
    bool first = true;
    Size sources = 1, edge_begin = 0, layer = 0;
    bool compressed = false;

    Slice take(const int* d, Size moments, Size max_rows, bool has_data) {
        if (bool(d[0]) != first || d[2] < 0 || d[3] < 0 || d[4] < 0 || d[5] < 0 ||
                (d[3] && !has_data) || Size(d[4])+Size(d[5]) > max_rows)
            throw std::invalid_argument("invalid carry graph descriptor");
        const bool last = d[1] != 0;
        const Size dests = last ? moments : Size(d[2]);
        Slice s{first,last,compressed,sources,dests,Size(d[3]),Size(d[4]),Size(d[5]),
                compressed ? layer : edge_begin};
        ++layer;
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
    Graph(int layers, const int* desc, Size moments, Size max_rows, bool has_data, bool compressed = false) {
        Cursor cursor;
        cursor.compressed=compressed;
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

inline const NarrowProduct::Snapshot& snapshot(std::vector<NarrowProduct::Snapshot>& cache,
        Size count, Size index, const NarrowProduct& kernel, const U* data, Size length) {
    if (cache.empty()) cache.resize(count);
    auto& rep = cache[index];
    if (rep.empty()) kernel.forward(rep,data,length);
    return rep;
}

// A bank belongs to one slot. Decode 128-bit elements without assuming
// alignment of the caller's uint64_t buffer, and cache degrees across starts.
template<class T> class WordPowers {
    const U* base;
    Size stride, n;
    T mask;
    std::vector<T> decoded;
    std::vector<Size> degrees;
    std::unique_ptr<std::once_flag[]> locks;
    const bool shared;
public:
    std::vector<NarrowProduct::Snapshot> spectra;
    WordPowers(const U* p, Size step, Size degree, Size count, T m, bool parallel = false)
        : base(p), stride(step), n(degree), mask(m), degrees(count, Size(-1)),
          locks(parallel ? new std::once_flag[count] : nullptr), shared(parallel) {
        if (parallel) spectra.resize(count);
        if constexpr (sizeof(T) != sizeof(U))
            decoded.resize(fc_ring::detail::checked_product(count,n));
    }

    const NarrowProduct::Snapshot& spectrum(Size i, const NarrowProduct& kernel,
                                             const U* data, Size length) {
        if (!shared) return snapshot(spectra,degrees.size(),i,kernel,data,length);
        std::call_once(locks[i],[&]{ kernel.forward(spectra[i],data,length); });
        return spectra[i];
    }

    const T* get(Size i, Size& length) {
        const U* row = base+i*stride;
        const T* b;
        if constexpr (sizeof(T) == sizeof(U)) b = row;
        else b = decoded.data()+i*n;
        if (degrees[i] == Size(-1)) {
            if constexpr (sizeof(T) != sizeof(U))
                for (Size k=0; k<n; ++k) decoded[i*n+k] = load<T>(row+2*k);
            Size d = n;
            while (d && !(b[d-1]&mask)) --d;
            degrees[i] = d;
        }
        length = degrees[i];
        return b;
    }
    void prepare() {
        if (!shared) return;
        Size length;
        for (Size i=0; i<degrees.size(); ++i) get(i,length);
    }

};

// The polynomial product runs in the native unsigned word ring. Its low P
// bits are exactly the projection to Z/(2^P), including after sparse reduction.
template<class T> class WordContraction {
    Size n;
    const int* lower;
    int lower_count;
    T mask;
    std::vector<T> next, tmp, scratch;
    NarrowProduct narrow;
    std::vector<Size> src_degree;
    void convolve(const T* a, Size na, const T* b, Size nb, const Edge& e, const Slice& s,
                  std::vector<NarrowProduct::Snapshot>& sources, WordPowers<T>& local) {
        if constexpr (sizeof(T) == sizeof(U)) {
            if (narrow.caches(na,nb)) {
                const auto& fa = snapshot(sources,s.sources,e.src,narrow,a,na);
                const auto& fb = local.spectrum(e.power,narrow,b,nb);
                narrow.from_snapshots(tmp.data(),fa,fb,na+nb-1);
                return;
            }
            if (narrow.enabled()) {
                narrow.product(tmp.data(),a,na,b,nb);
                return;
            }
        }
        if (na == nb && na > 16) {
            balanced_product(tmp.data(),a,b,na,scratch.data());
        } else {
            std::fill_n(tmp.data(),na+nb-1,T(0));
            for (Size i=0; i<na; ++i)
                for (Size j=0; j<nb; ++j) tmp[i+j] += a[i]*b[j];
        }
    }
public:
    WordContraction(Size degree, const int* low, int count, T m)
        : n(degree), lower(low), lower_count(count), mask(m), tmp(2*n-1),
          scratch(n > 16 ? fc_ring::detail::checked_product(5,n) : 0),
          narrow(n, sizeof(T) == sizeof(U) ? U(m) : ~U(0)) {}

    template<class Factor>
    void slice(const Slice& s, const Edge* edges, Factor factor, WordPowers<T>& local,
               std::vector<T>& state, T* final, Size final_stride, const int* final_map = nullptr) {
        const T unit = 1;
        const T* sources = s.first ? &unit : state.data();
        if (!s.last) next.assign(fc_ring::detail::checked_product(s.destinations,n),0);
        T* dst = s.last ? final : next.data();
        const Size stride = s.last ? final_stride : n;
        std::vector<NarrowProduct::Snapshot> spectra;
        src_degree.assign(s.sources, s.first ? Size(1) : Size(-1));
        for (Size j=0; j<s.count; ++j) {
            const auto& e = s.edge(edges,j);
            check_edge(s,e);
            const T f = factor(e);
            if (!f) continue;
            const T* a = sources+Size(e.src)*n;
            Size& na = src_degree[e.src];
            if (na == Size(-1)) {
                na = n;
                while (na && !(a[na-1]&mask)) --na;
            }
            if (!na) continue;
            Size nb;
            const T* b = local.get(e.power,nb);
            if (!nb) continue;
            T* c = dst+Size(s.last && final_map ? final_map[e.dst] : int(e.dst))*stride;
            if (nb == 1) {
                const T t = b[0]*f;
                for (Size i=0; i<na; ++i) c[i] += a[i]*t;
            } else if (na == 1) {
                const T t = a[0]*f;
                for (Size i=0; i<nb; ++i) c[i] += b[i]*t;
            } else {
                const Size used = na+nb-1;
                convolve(a,na,b,nb,e,s,spectra,local);
                for (Size i=used; i-- > n;)
                    for (int k=0; k<lower_count; ++k) tmp[i-n+lower[k]] -= tmp[i];
                for (Size i=0; i<std::min(n,used); ++i) c[i] += tmp[i]*f;
            }
        }
        if (!s.last) next.swap(state);
    }
};

template<class T, class Provider>
void direct_slots(const RingRL& r, Size stride, Size moments, const Graph& graph,
                  const int* lower, int lower_count, const Edge* edges, Size fw,
                  const U* factors, U* out, Provider&& get_slot, int threads=1) {
    const T mask = ~T(0) >> (sizeof(T)*8-r.L);
    WordContraction<T> run(r.n,lower,lower_count,mask);
    std::vector<T> result(fc_ring::detail::checked_product(moments,r.n));
    auto factor = [&](const Edge& e) {
        const U* f = factors+Size(e.factor)*fw;
        if constexpr (sizeof(T)>sizeof(U))
            return T(f[0]) | ((fw > 1 ? T(f[1]) : T(0)) << 64);
        else return *f;
    };
    const Size h = graph.path_length;
    if (h && graph.uniform) {
        std::vector<std::vector<T>> states(graph.slices.size()/h);
        SlotWorkers pool(threads,states.size());
        std::vector<WordContraction<T>> extra;
        for (Size k=1; k<pool.size(); ++k) extra.emplace_back(r.n,lower,lower_count,mask);
        std::vector<std::vector<T>> partial(pool.size()>1 ? states.size() : 0);
        for (Size i=0; i<h; ++i) {
            WordPowers<T> bank(get_slot(i),stride,r.n,graph.slices[i].num,mask,pool.size()>1);
            bank.prepare();
            pool.run(states.size(),[&](Size worker, Size j) {
                const auto& s=graph.slices[j*h+i];
                T* dest = result.data();
                if (s.last && !partial.empty()) { partial[j].resize(result.size()); dest=partial[j].data(); }
                (worker ? extra[worker-1] : run).slice(s,edges,factor,bank,states[j],dest,r.n);
            });
        }
        for (const auto& row : partial)
            for (Size i=0; i<result.size(); ++i) result[i] += row[i];
    } else {
        std::vector<T> state;
        for (Size i=0; i<graph.slices.size(); ++i) {
            const auto& s = graph.slices[i];
            WordPowers<T> bank(get_slot(i),stride,r.n,s.num,mask);
            run.slice(s,edges,factor,bank,state,result.data(),r.n);
        }
    }
    std::fill_n(out,fc_ring::detail::checked_product(moments,stride),U(0));
    for (Size j=0; j<moments; ++j)
        for (Size i=0; i<r.n; ++i) {
            const T val = result[j*r.n+i]&mask;
            U* c = out+j*stride+i*r.W;
            *c = U(val);
            if constexpr (sizeof(T)>sizeof(U)) c[1] = U(val>>64);
        }
}

inline int narrow_bits(const Graph& graph, const Edge* edges, Size fw, const U* factors,
                       int L, const int* local_v2, const int* recipe_ids) {
    return PrecisionPlan(L,graph,edges,fw,factors,local_v2,recipe_ids).precision;
}

// Add a word times 2^shift to one full-width coefficient. The only discarded
// carry is above the requested precision. This also handles contributions to
// a shared terminal moment with different guaranteed valuations.
inline void add_shifted(U* dst, Size W, U top_mask, U value, int shift) {
    Size k = Size(shift)/64;
    const unsigned b = unsigned(shift)%64;
    U old = dst[k];
    dst[k] += value << b;
    U carry = dst[k] < old;
    if (++k < W && b) {
        dst[k] = fc_ring::detail::add_word(dst[k],value>>(64-b),carry);
        ++k;
    }
    while (carry && k<W) { carry = (++dst[k++] == 0); }
    dst[W-1] &= top_mask;
}

// Compact scalar output uses three limbs per moment: exact unit count,
// normalized scalar, and its guaranteed power of two. Verify descent only
// after summing every start at its own terminal valuation.
template<class State,class Provider>
void run_projected_slots(Size n, int L, Size moments, const Graph& graph, const Edge* edges,
                      Size fw, const U* factors, const int* lower, int lower_count,
                      U* out, PrecisionPlan& plan,
                      Provider&& get_slot, int threads=1, bool compact=false, Size slot_limit=0,
                      double* elapsed=nullptr) {
    const int P = plan.precision;
    const Size W = (Size(L)+63)/64, h = graph.path_length;
    const Size stride = compact ? 3 : fc_ring::detail::checked_product(n,W);
    std::fill_n(out,fc_ring::detail::checked_product(moments,stride),U(0));
    if (!h) return;
    const U mask = ~U(0) >> (64-P), top_mask = ~U(0) >> ((64-unsigned(L)%64)%64);
    const Size starts = graph.slices.size()/h;
    std::vector<std::vector<State>> states(starts), terminal(starts);
    std::vector<int> index(moments,-1), base_shift(moments,L);
    std::vector<Size> active, order;
    for (Size j=0; j<starts; ++j) {
        const int unit = plan.unit_destination[j];
        if (unit >= 0) {
            if (compact) ++out[3*Size(unit)];
            else add_shifted(out+Size(unit)*stride,W,top_mask,1,0);
            continue;
        }
        order.push_back(j);
        const Size q = (j+1)*h-1;
        for (Size d=0; d<moments; ++d) {
            const int v = plan.destination_shift[plan.offsets[q]+d];
            if (v == L) continue;
            base_shift[d] = std::min(base_shift[d],v);
            if (index[d] < 0) { index[d]=int(active.size()); active.push_back(d); }
        }
    }
    // Large starts first, using a representative interior slice.
    const Size middle = h/2;
    std::stable_sort(order.begin(),order.end(),[&](Size a,Size b){
        return graph.slices[a*h+middle].count > graph.slices[b*h+middle].count;
    });
    SlotWorkers pool(threads,order.size());
    constexpr bool bytes = std::is_same<State,std::uint8_t>::value;
    using Runner = std::conditional_t<bytes,ByteStateContraction,WordContraction<U>>;
    std::vector<Runner> runners;
    runners.reserve(pool.size());
    for (Size k=0; k<pool.size(); ++k) runners.emplace_back(n,lower,lower_count,mask);
    const Size stop = slot_limit ? std::min(slot_limit,h) : h;
    std::chrono::steady_clock::time_point begin;
    for (Size i=0; i<stop; ++i) {
        if (elapsed && i==std::min<Size>(5,stop-1)) begin=std::chrono::steady_clock::now();
        const auto* powers=get_slot(i,pool,P);
        WordPowers<U> local(powers,n,n,graph.slices[i].num,mask,pool.size()>1);
        std::optional<WordPowers<U>> binary_local;
        if constexpr (bytes) {
            if (mask!=1) {
                binary_local.emplace(powers,n,n,graph.slices[i].num,1,pool.size()>1);
                binary_local->prepare();
            }
        }
        local.prepare();
        pool.run(order.size(),[&](Size worker, Size task) {
            const Size start = order[task], q = start*h+i;
            const Slice& s = graph.slices[q];
            auto factor = [&](const Edge& e) -> NormalizedFactor {
                const int bits = plan.required[plan.offsets[q]+e.dst];
                if (!bits) return {};
                const int shift = plan.edge_shift(q,s,e);
                if (shift >= bits) return {};
                const U* f = factors+Size(e.factor)*fw;
                const int v = PrecisionPlan::factor_v2(f,fw,L);
                return {(PrecisionPlan::odd_part_low(f,fw,v)<<shift)&mask, bits-shift};
            };
            if (s.last) terminal[start].resize(fc_ring::detail::checked_product(n,active.size()));
            if constexpr (bytes) {
                runners[worker].slice(s,edges,factor,local,binary_local ? *binary_local : local,
                                      states[start],terminal[start].data(),index.data());
            } else {
                auto weight = [&](const Edge& e){ return factor(e).weight; };
                runners[worker].slice(s,edges,weight,local,states[start],terminal[start].data(),n,index.data());
            }
        });
    }
    if (elapsed) *elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
    if (stop != h) return;
    for (Size d : active) {
        const int base = base_shift[d];
        const U keep = ~U(0) >> (64-(L-base));
        std::vector<U> sum(n);
        for (Size start=0; start<starts; ++start) {
            if (terminal[start].empty()) continue;
            const int v = plan.destination_shift[plan.offsets[(start+1)*h-1]+d];
            if (v == L) continue;
            const State* row = terminal[start].data()+Size(index[d])*n;
            for (Size k=0; k<n; ++k) sum[k] += U(row[k]) << (v-base);
        }
        if (compact) {
            for (Size k=1; k<n; ++k)
                if (sum[k]&keep) throw std::runtime_error("moment did not descend to scalar subring");
            out[3*d+1] = sum[0]&keep;
            out[3*d+2] = U(base);
        } else {
            for (Size k=0; k<n; ++k) add_shifted(out+d*stride+k*W,W,top_mask,sum[k]&keep,base);
        }
    }
}

template<class Provider>
void run_narrow_slots(Size n, int L, Size moments, const Graph& graph, const Edge* edges,
                      Size fw, const U* factors, const int* lower, int lower_count,
                      const int* local_v2, const int* recipe_ids, U* out, int available_bits,
                      Provider&& get_slot, int threads=1, bool compact=false, Size slot_limit=0,
                      double* elapsed=nullptr) {
    PrecisionPlan plan(L,graph,edges,fw,factors,local_v2,recipe_ids);
    if (plan.precision>64 || plan.precision>available_bits)
        throw std::invalid_argument("insufficient normalized local precision");
    plan.trace_required(graph,edges);
    if (plan.precision<=8) {
        run_projected_slots<std::uint8_t>(n,L,moments,graph,edges,fw,factors,lower,lower_count,
            out,plan,get_slot,threads,compact,slot_limit,elapsed);
    } else {
        run_projected_slots<U>(n,L,moments,graph,edges,fw,factors,lower,lower_count,
            out,plan,get_slot,threads,compact,slot_limit,elapsed);
    }
}

struct Entry {
    std::ptrdiff_t degree = -2;
    std::optional<NttRep> spectrum;
    fc_teich::FermatProduct::Rep fermat;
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
    std::unique_ptr<fc_teich::FermatProduct> fermat;
    bool karatsuba = false;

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
        const Entry* state;
        const Entry* power;
        const U* factor;
        Size len;
    };
    std::vector<Term> terms;

    void add_single(U* dst, const Term& t) {
        if (fermat) {
            if (!fermat->try_add(*t.state->fermat,*t.power->fermat,1))
                throw std::logic_error("Fermat product exceeds single-term bound");
            fermat->finish(product.data(),ws);
            scale(dst,product.data(),t.factor,t.len);
        } else if (t.len == 1)
            r.mul_add_from_ntt_u64(dst,*t.state->spectrum,*t.power->spectrum,t.factor[0],ws);
        else r.mul_add_from_ntt_limbs(dst,*t.state->spectrum,*t.power->spectrum,t.factor,t.len,ws);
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
        const U cap = fermat ? fermat->weight_limit() : r.ntt_weight_limit();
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
                if (!fermat && !sum) sum.emplace(r);
                for (Size j = i; j < end; ++j) {
                    const auto& t = terms[j];
                    U w = first.len == 1 ? t.factor[0]/common : 1;
                    const bool ok = fermat ? fermat->try_add(*t.state->fermat,*t.power->fermat,w)
                                          : r.try_add_ntt(*sum,*t.state->spectrum,*t.power->spectrum,w);
                    if (!ok) throw std::logic_error("spectral weight exceeds group bound");
                }
                const U* f = first.len == 1 ? &common : first.factor;
                if (fermat) {
                    fermat->finish(product.data(),ws);
                    scale(dst,product.data(),f,first.len);
                } else r.add_ntt_sum(dst,*sum,ws,f,first.len);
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
        const bool short_wide = mode == 0 && r.W >= 3 &&
            (std::min(da,db) <= 8 || Size(std::max(da,db)+1) <= r.n/8);
        if (karatsuba || short_wide || (!fermat && mode < 3 && r.direct_product(Size(da)+1, Size(db)+1))) {
            if (karatsuba || short_wide) r.mul_karatsuba(product.data(),a,b,Size(da)+1,Size(db)+1,ws);
            else r.mul_deg(product.data(),a,b,db,ws);
            scale(dst,product.data(),f,len);
            return;
        }
        Entry& sa = prev.entries[e.src];
        Entry& sb = local.entries[e.power];
        if (fermat) {
            if (!sa.fermat) sa.fermat = fermat->to_fermat(a);
            if (!sb.fermat) sb.fermat = fermat->to_fermat(b);
        } else {
            prev.spectrum(e.src,r,ws);
            local.spectrum(e.power,r,ws);
        }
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
        const bool collect = s.count > 1 && (fermat ? fermat->weight_limit() > 1 :
            !karatsuba && (mode == 3 || (mode == 0 && !r.direct_product(r.n,r.n))) &&
            r.ntt_weight_limit() > 1);
        if (collect) {
            // Visit the incoming edges of each destination consecutively, so
            // the entire slice needs only one pending spectral sum buffer.
            std::vector<Size> ends(s.destinations), order(s.count);
            for (Size i = 0; i < s.count; ++i) {
                const Edge& e = s.edge(edges,i);
                check_edge(s,e);
                ++ends[e.dst];
            }
            for (Size i = 1; i < ends.size(); ++i) ends[i] += ends[i-1];
            for (Size i = s.count; i--;) order[--ends[s.edge(edges,i).dst]] = i;
            for (Size d = 0; d < s.destinations; ++d) {
                U* row = dst+d*r.words;
                const Size end = d+1 < s.destinations ? ends[d+1] : s.count;
                for (Size j = ends[d]; j < end; ++j)
                    edge(s.edge(edges,order[j]),prev,local,row,end-ends[d] > 1);
                if (!terms.empty()) finish_destination(row);
            }
        } else {
            for (Size j = 0; j < s.count; ++j) {
                const Edge& e = s.edge(edges,j);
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
          product(r.words), scalar_product(r.W) {
        const auto backend = mode == 0 ? fc_wide::choose_product(r,true) : fc_wide::Backend::legacy;
        if (mode == 5 || backend == fc_wide::Backend::fermat)
            fermat = fc_teich::make_fermat_product(r);
        if (mode == 5 && !fermat) throw std::invalid_argument("unsupported Fermat geometry");
        karatsuba = mode == 6 || backend == fc_wide::Backend::karatsuba;
    }

    template<class Provider>
    void run_slots(const Graph& graph, U* out, Provider&& get_slot, int threads=1) {
        std::fill_n(out,fc_ring::detail::checked_product(moment_count,stride),U(0));
        const Size h = graph.path_length;
        if (!h) return;
        std::vector<std::vector<U>> states(graph.slices.size()/h);
        std::vector<U> compact(stride == r.words ? 0 : moment_count*r.words);
        U* result = compact.empty() ? out : compact.data();
        SlotWorkers pool(threads,states.size());
        std::vector<std::unique_ptr<Runner>> extra;
        for (Size k=1; k<pool.size(); ++k)
            extra.emplace_back(new Runner(r,moment_count,stride,factor_W,factors,packed,edges,mode));
        std::vector<std::vector<U>> partial(pool.size()>1 ? states.size() : 0);
        for (Size i=0; i<h; ++i) {
            const U* rows = get_slot(i);
            std::vector<Bank> banks(pool.size());
            for (auto& local : banks) local={rows,stride,std::vector<Entry>(graph.slices[i].num)};
            pool.run(states.size(),[&](Size k, Size j) {
                const auto& s=graph.slices[j*h+i];
                U* dest = result;
                if (s.last && !partial.empty()) {
                    partial[j].resize(moment_count*r.words);
                    dest=partial[j].data();
                }
                (k ? *extra[k-1] : *this).slice(s,banks[k],states[j],dest);
            });
        }
        for (const auto& row : partial)
            for (Size d=0; d<moment_count; ++d)
                r.add_inplace(result+d*r.words,row.data()+d*r.words);
        if (!compact.empty())
            for (Size j=0; j<moment_count; ++j) std::copy_n(result+j*r.words,r.words,out+j*stride);
    }

    void run(const Graph& graph, U* out) {
        if (graph.uniform && (fermat || karatsuba || mode >= 3 ||
                              (mode != 2 && !r.direct_product(r.n,r.n)))) {
            run_slots(graph,out,[&](Size i) {
                return packed ? packed+graph.slices[i].offset*stride : nullptr;
            });
            return;
        }
        U* moments = out;
        std::vector<U> scalar_moments;
        const Size output_words = fc_ring::detail::checked_product(moment_count,stride);
        std::fill_n(out,output_words,U(0));
        if (stride != r.words) {
            scalar_moments.resize(moment_count*r.words);
            moments = scalar_moments.data();
        }
        std::vector<U> state;
        for (const auto& s : graph.slices) {
            Bank local = powers(s);
            slice(s,local,state,moments);
        }
        if (stride != r.words) {
            for (Size j = 0; j < moment_count; ++j)
                std::copy_n(moments+j*r.words,r.words,out+j*stride);
        }
    }
};

template<class Provider>
void run_slots(const RingRL& r, Size stride, Size moments, const Graph& graph,
               const Edge* edges, Size fw, const U* factors, U* out,
               const int* lower, int lower_count, Provider&& get_slot, int threads=1) {
    if (!graph.uniform) throw std::invalid_argument("slot order requires a uniform graph");
    if (r.W <= 2 && r.direct_product(r.n,r.n)) {
        if (r.W == 1)
            direct_slots<U>(r,stride,moments,graph,lower,lower_count,edges,fw,factors,out,get_slot,threads);
        else direct_slots<unsigned __int128>(r,stride,moments,graph,lower,lower_count,edges,fw,
                                             factors,out,get_slot,threads);
    } else {
        Runner run(r,moments,stride,fw,factors,nullptr,edges,0);
        run.run_slots(graph,out,get_slot,threads);
    }
}

} // namespace fc_contract

extern "C" [[gnu::used]] inline int carry_run_wide_view(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int edge_view, int factor_W, const std::uint64_t* factors,
        const std::uint64_t* local_powers, std::uint64_t* out_moments, int scalar, int mode) {
    using namespace fc_contract;
    try {
        if (n <= 0 || J < 0 || L <= 0 || lower_count < 0 || layers < 0 || factor_W <= 0 ||
            (layers && !desc) || !out_moments || mode < 0 || mode > 6) return -1;
        const Size moments = Size(J)+1;
        const Size degree = scalar ? 1 : Size(n);
        const Size W = (Size(L)+63)/64;
        const Size stride = fc_ring::detail::checked_product(Size(n),W);
        const Size max_rows = std::vector<U>().max_size()/stride;
        if (moments > max_rows) return -1;
        const int* low = scalar ? nullptr : lower;
        const int count = scalar ? 0 : lower_count;
        const RingRL r(degree,L,low,count,mode == 0 || mode == 3);
        const Graph graph(layers,desc,moments,max_rows,edges && factors && local_powers,edge_view);
        if (mode < 2 && W <= 2 && (degree <= 32 || r.direct_product(degree,degree))) {
            auto get_slot = [&](Size i) {
                return local_powers ? local_powers+graph.slices[i].offset*stride : nullptr;
            };
            if (W == 1)
                direct_slots<U>(r,stride,moments,graph,low,count,edges,factor_W,factors,out_moments,get_slot);
            else direct_slots<unsigned __int128>(r,stride,moments,graph,low,count,edges,factor_W,
                                                factors,out_moments,get_slot);
        } else {
            Runner run(r,moments,stride,factor_W,factors,local_powers,edges,mode);
            run.run(graph,out_moments);
        }
        return 0;
    } catch (...) { return -1; }
}

extern "C" [[gnu::used]] inline int carry_run_wide_mode(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int factor_W, const std::uint64_t* factors,
        const std::uint64_t* local_powers, std::uint64_t* out_moments, int scalar, int mode) {
    return carry_run_wide_view(n,J,L,lower_count,lower,layers,desc,edges,0,factor_W,factors,
                               local_powers,out_moments,scalar,mode);
}

extern "C" [[gnu::used]] inline int carry_run_wide(
        int n, int J, int L, int lower_count, const int* lower, int layers,
        const int* desc, const Edge* edges, int factor_W, const std::uint64_t* factors,
        const std::uint64_t* local_powers, std::uint64_t* out_moments, int scalar) {
    return carry_run_wide_mode(n,J,L,lower_count,lower,layers,desc,edges,factor_W,
                               factors,local_powers,out_moments,scalar,0);
}

#endif
