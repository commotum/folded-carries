#pragma once
#include "ring.hpp"
#include "checkpoint.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <exception>
#include <map>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace wd {
struct Level {
    uint32_t length = 0, live = 0, kernel = 0;
    uint64_t scheduled = 0, products = 0, forward = 0, inverse = 0;
    double seconds = 0;
};
struct Result {
    int sign = 0, q = 0, t = 0;
    bool complete = false;
    uint64_t scheduled = 0, products = 0, forward = 0, inverse = 0, peak_live = 0;
    unsigned kernel = 0;
    std::vector<Level> levels;
};
namespace eval_detail {
using Clock = std::chrono::steady_clock;
using Slots = std::vector<Elem>;
using Pair = std::pair<int,int>;
using Rows = std::vector<std::vector<Pair>>;

inline void trace_level(const PeriodRing& ring, const Level& rec) {
    uint64_t hwm = 0;
    std::ifstream status("/proc/self/status");
    std::string line;
    while (std::getline(status,line)) {
        if (line.compare(0,6,"VmHWM:")==0) {
            hwm = std::strtoull(line.c_str()+6,nullptr,10);
            break;
        }
    }
    std::fprintf(stderr,
                 "Welch level n=%u length=%u live=%u scheduled=%llu products=%llu "
                 "forward=%llu inverse=%llu seconds=%.6f VmHWM_KiB=%llu\n",
                 ring.n,rec.length,rec.live,
                 static_cast<unsigned long long>(rec.scheduled),
                 static_cast<unsigned long long>(rec.products),
                 static_cast<unsigned long long>(rec.forward),
                 static_cast<unsigned long long>(rec.inverse),rec.seconds,
                 static_cast<unsigned long long>(hwm));
    std::fflush(stderr);
}

class Reader {
    const std::vector<int32_t>& words_;
    size_t pos_ = 0;
public:
    explicit Reader(const std::vector<int32_t>& words) : words_(words) {}
    int get() {
        if (pos_ == words_.size()) throw std::invalid_argument("truncated schedule");
        return words_[pos_++];
    }
    unsigned count() {
        int k = get();
        if (k < 0) throw std::invalid_argument("negative schedule size");
        return static_cast<unsigned>(k);
    }
    void skip(size_t count) {
        if (count > words_.size() - pos_) throw std::invalid_argument("truncated schedule");
        pos_ += count;
    }
    void finish() const {
        if (pos_ != words_.size()) throw std::invalid_argument("trailing schedule words");
    }
};

// The calling thread participates so the selected worker count is a hard limit.
template<class Fn> void parallel_indexed(size_t count, unsigned workers, Fn fn) {
    if (!count) return;
    workers = static_cast<unsigned>(std::min<size_t>(count,workers));
    if (workers <= 1) {
        for (size_t i=0; i<count; ++i) fn(i,0);
        return;
    }
    std::atomic<size_t> next{0};
    std::mutex lock;
    std::exception_ptr failure;
    auto run = [&](unsigned worker) {
        try {
            for (;;) {
                size_t i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= count) return;
                fn(i,worker);
            }
        } catch (...) {
            next.store(count, std::memory_order_relaxed);
            std::lock_guard<std::mutex> hold(lock);
            if (!failure) failure = std::current_exception();
        }
    };
    std::vector<std::thread> pool;
    try {
        for (unsigned i=1; i<workers; ++i) pool.emplace_back(run,i);
    } catch (...) {
        next.store(count);
        for (auto& worker : pool) worker.join();
        throw;
    }
    run(0);
    for (auto& worker : pool) worker.join();
    if (failure) std::rethrow_exception(failure);
}

template<class Fn> void parallel(size_t count, unsigned workers, Fn fn) {
    parallel_indexed(count,workers,[&](size_t i,unsigned) { fn(i); });
}

// Amortize thread startup on tiny periods. At full scale every transform
// qualifies for its own worker, including individual terminal batches.
inline unsigned team_size(size_t jobs, size_t p, unsigned requested) {
    const size_t jobs_per_worker = std::max<size_t>(1,8192/p);
    return std::min<size_t>(requested,(jobs+jobs_per_worker-1)/jobs_per_worker);
}

using Recipe = std::vector<int>;
inline std::vector<Recipe> recipes(Reader& in, unsigned count, unsigned letters) {
    std::vector<Recipe> out(count);
    for (Recipe& r : out) {
        in.count();  // Valuation is already reflected in the destination slot.
        for (unsigned label=0; label<letters; ++label) {
            unsigned mult = in.count();
            if (mult > 3) throw std::invalid_argument("invalid recipe multiplicity");
            for (unsigned j=0; j<mult; ++j) r.push_back(static_cast<int>(label));
        }
    }
    return out;
}

// Each recipe is a short sorted sequence of letter IDs. All monomials at a
// given depth depend only on the preceding depth and can be formed in parallel.
inline Slots weights(const PeriodRing& ring, const Slots& letters,
                     const std::vector<Recipe>& recipes_in, unsigned mask,
                     unsigned threads, uint64_t& products, bool packed_binary) {
    struct Node { size_t parent, label, depth; };
    std::vector<Node> nodes{{0,0,0}};
    std::map<std::pair<size_t,int>,size_t> children;
    std::vector<size_t> leaf;
    std::vector<unsigned> scales;
    size_t deepest = 0;
    for (const Recipe& recipe : recipes_in) {
        size_t parent = 0;
        unsigned scale = 1;
        int last = -1, run = 0;
        for (int k : recipe) {
            run = k == last ? run+1 : 1;
            if (run == 3) scale = 3;
            last = k;
            auto at = children.emplace(std::make_pair(parent,k),nodes.size());
            if (at.second) {
                size_t depth = nodes[parent].depth+1;
                nodes.push_back({parent,static_cast<size_t>(k),depth});
                deepest = std::max(deepest,depth);
            }
            parent = at.first->second;
        }
        leaf.push_back(parent);
        scales.push_back(scale);
    }
    Slots monomials(nodes.size());
    monomials[0] = ring.scalar(1);
    for (size_t d=1; d<=deepest; ++d) {
        std::vector<size_t> at_depth;
        for (size_t i=1;i<nodes.size();++i) if(nodes[i].depth==d) at_depth.push_back(i);
        for (size_t i : at_depth)
            products += !monomials[nodes[i].parent].is_scalar() && !letters[nodes[i].label].is_scalar();
        parallel(at_depth.size(), team_size(at_depth.size(),ring.p,threads), [&](size_t j) {
            size_t i = at_depth[j];
            monomials[i] = ring.multiply(monomials[nodes[i].parent],letters[nodes[i].label],mask,packed_binary);
        });
    }
    Slots out(leaf.size());
    for (size_t j=0; j<leaf.size(); ++j) out[j] = ring.scale(monomials[leaf[j]],scales[j],mask);
    return out;
}

// Preserve exact equality (the hash is only a lookup hint). Shared immutable
// coordinates subsequently share a transform, including across different keys.
inline void intern_values(Slots& values) {
    std::unordered_multimap<size_t,size_t> seen;
    for (size_t i=0; i<values.size(); ++i) {
        Elem& value = values[i];
        if (value.is_scalar()) continue;
        auto bytes = value.bytes();
        size_t h = std::hash<std::string_view>{}(bytes);
        auto range = seen.equal_range(h);
        bool found = false;
        for (auto it=range.first;it!=range.second;++it) {
            const Elem& prev = values[it->second];
            if (prev.identity() == value.identity() || prev.bytes() == bytes) {
                value = prev;
                found = true;
                break;
            }
        }
        if (!found) seen.emplace(h,i);
    }
}

struct Operand {
    Elem source;
    unsigned shift;
    bool product = false;
    Spectrum transform;
    Packed packed;
};
struct Term {
    std::ptrdiff_t a, b;   // (-1,-1) is a scalar; (-1,b) is a linear term.
    unsigned weight;
    bool operator<(const Term& other) const {
        return std::tie(a,b,weight) < std::tie(other.a,other.b,other.weight);
    }
};

// Canonicalize each sum before materializing its transforms. Identical rows
// share their value; equal terms combine over the actual coefficient ring.
inline Slots contract(const PeriodRing& ring, const Rows& rows, const Slots& left,
                      const Slots& right, unsigned shift, unsigned mask,
                      unsigned threads, unsigned kernel, Level& record, unsigned& selected,
                      bool terminal=false) {
    std::vector<Operand> ops;
    std::unordered_map<const void*,std::ptrdiff_t> ids[2];
    auto index = [&](const Elem& e,unsigned side) {
        if (shift == 0) side = 0;
        auto it = ids[side].emplace(e.identity(),static_cast<std::ptrdiff_t>(ops.size()));
        if (it.second) ops.push_back({e,side ? shift : 0,false,{},{}});
        return it.first->second;
    };
    std::map<std::vector<Term>,size_t> distinct;
    std::vector<const std::vector<Term>*> expressions;
    std::vector<size_t> dests;
    uint64_t weighted_products = 0;
    for (const auto& row : rows) {
        std::vector<Term> expr;
        record.scheduled += row.size();
        for (auto ij : row) {
            const auto& l = left.at(ij.first);
            const auto& r = right.at(ij.second);
            std::ptrdiff_t a=-1,b=-1;
            unsigned w=1;
            if (l.is_scalar()) w *= l.scalar; else a = index(l,0);
            if (r.is_scalar()) w *= r.scalar; else b = index(r,1);
            if (a>b) std::swap(a,b);
            w &= mask;
            if (w) expr.push_back({a,b,w});
        }
        std::sort(expr.begin(),expr.end());
        size_t j = 0;
        for (size_t i=0; i<expr.size();) {
            Term term = expr[i++];
            while (i<expr.size() && expr[i].a==term.a && expr[i].b==term.b)
                term.weight += expr[i++].weight;
            term.weight &= mask;
            if (term.weight) expr[j++] = term;
        }
        expr.resize(j);
        auto at = distinct.emplace(std::move(expr),expressions.size());
        dests.push_back(at.first->second);
        if (!at.second) continue;
        expressions.push_back(&at.first->first);
        for (const Term& term : *expressions.back()) {
            if (term.a>=0) {
                ops[term.a].product = ops[term.b].product = true;
                weighted_products += term.weight;
            }
        }
    }

    unsigned method = mask == 7 ? 2 : kernel;
    if (!method && weighted_products) {
        auto cost = support_costs(ring.ntt,ring.p);
        size_t forwards = 0, inverses = 0;
        for (const auto& op : ops) forwards += op.product;
        for (const auto* expression : expressions) {
            inverses += !expression->empty() && expression->back().a>=0;
        }
        double fft = forwards*cost.forward + inverses*cost.inverse + weighted_products*cost.mac;
        method = weighted_products*cost.packed <= fft ? 1 : 2;
    }
    if (!method) method = 1;
    if (weighted_products) record.kernel = selected = method;
    record.products = weighted_products;
    const bool ntt = method == 2;
    // A contraction owns all operand spectra. Finish and release this cache
    // before any later level starts. Each transform writes its own buffer.
    parallel(ops.size(),team_size(ops.size(),ring.p,threads),[&](size_t i) {
        auto& op = ops[i];
        if (!op.product) return;
        if (ntt) ring.forward(op.source,op.shift,op.transform);
        else ring.expand_packed(op.source,op.shift,op.packed);
    });
    if (ntt) for (const auto& op : ops) record.forward += op.product;
    const size_t limit = ntt ? ring.ntt.max_terms(mask) : 1;
    struct Job {
        size_t dest, cost;
        const std::vector<Term>* terms;
    };
    std::vector<Job> jobs;
    std::deque<std::vector<Term>> pieces;
    for (size_t j=0; j<expressions.size(); ++j) {
        const auto& expr = *expressions[j];
        if (!terminal) {
            size_t cost = 0;
            for (const auto& term : expr) cost += term.a >= 0 ? term.weight : 0;
            jobs.push_back({j,cost,&expr});
            continue;
        }
        // A terminal row is much longer than a bulk row and there are at
        // most two of them. Queue separate reconstruction batches (or packed
        // products) so different workers can evaluate the same destination.
        auto first = std::find_if(expr.begin(),expr.end(),[](const Term& t){return t.a>=0;});
        if (first != expr.begin()) {
            pieces.emplace_back(expr.begin(),first);
            jobs.push_back({j,0,&pieces.back()});
        }
        size_t used = 0;
        for (auto it=first; it!=expr.end(); ++it) {
            unsigned remaining = it->weight;
            while (remaining) {
                if (!used) {
                    pieces.emplace_back();
                    jobs.push_back({j,0,&pieces.back()});
                }
                unsigned take = std::min<size_t>(remaining,limit-used);
                pieces.back().push_back({it->a,it->b,take});
                jobs.back().cost += take;
                remaining -= take;
                used += take;
                if (used == limit) used = 0;
            }
        }
    }
    std::stable_sort(jobs.begin(),jobs.end(),[](const Job& a,const Job& b) {
        return a.cost > b.cost;
    });
    struct Workspace {
        Spectrum acc;
        Coeff cyclic;
        Packed binary, scratch;
    };
    const unsigned workers = team_size(jobs.size(),ring.p,threads);
    std::vector<Workspace> work(workers);
    Slots unique(expressions.size());
    std::vector<Coeff> raw(terminal ? expressions.size() : 0);
    for (auto& row : raw) row.resize(ring.p);
    std::vector<std::mutex> sum_lock(raw.size());
    std::vector<uint64_t> inverse_counts(jobs.size());
    parallel_indexed(jobs.size(),workers,[&](size_t i,unsigned worker) {
        const auto& job = jobs[i];
        auto& ws = work[worker];
        ws.cyclic.clear();
        ws.binary.clear();
        Elem accumulation = ring.scalar(0);
        ProductBatch batch(limit);
        auto flush = [&] {
            ring.ntt.symmetric_inverse_add(ws.acc,ws.cyclic,mask);
            ++inverse_counts[i];
        };
        for (const Term& term : *job.terms) {
            if (term.a < 0) {
                if (term.b<0) accumulation = ring.scalar(term.weight);
                else {
                    const auto& op = ops[term.b];
                    ring.add_scaled(accumulation,ring.frob(op.source,op.shift),term.weight,mask);
                }
            } else if (ntt) {
                for (unsigned k=0;k<term.weight;++k)
                    batch.add([&](bool first) {
                        ring.ntt.symmetric_mac(ws.acc,ops[term.a].transform,ops[term.b].transform,first);
                    },flush);
            } else {
                packed_mac(ws.binary,ops[term.a].packed,ops[term.b].packed,ring.p,ws.scratch);
            }
        }
        batch.finish(flush);
        if (terminal) {
            // Linear terms form a separate job. Each complete raw partial
            // contributes once. Addition mod 8 and XOR are order-independent.
            if (job.cost == 0) ring.expand(accumulation,0,ws.cyclic);
            std::lock_guard<std::mutex> hold(sum_lock[job.dest]);
            auto& sum = raw[job.dest];
            if (!ws.binary.empty()) {
                for (size_t k=0;k<sum.size();++k) sum[k] ^= (ws.binary[k/64]>>(k%64)) & 1;
            } else {
                for (size_t k=0;k<sum.size();++k) sum[k]=(sum[k]+ws.cyclic[k]) & mask;
            }
        } else {
            if (!ws.binary.empty())
                ring.add_scaled(accumulation,ring.compress_packed(ws.binary),1,mask);
            if (!ws.cyclic.empty())
                ring.add_scaled(accumulation,ring.compress(ws.cyclic,mask),1,mask);
            unique[job.dest] = std::move(accumulation);
        }
    });
    // Full cyclic descent includes all t members of each coset.
    for (size_t j=0;j<raw.size();++j) {
        const auto& row = raw[j];
        const uint8_t common = row[1];
        if (!std::all_of(row.begin()+1,row.end(),[common](uint8_t x){return x==common;}))
            throw std::logic_error("terminal cyclic coefficients failed scalar descent");
        unique[j]=ring.scalar((unsigned(row[0])-common) & mask);
    }
    for (auto count : inverse_counts) record.inverse += count;
    work.clear();
    ops.clear();
    intern_values(unique);
    Slots out;
    out.reserve(dests.size());
    for (size_t j : dests) out.push_back(unique[j]);
    return out;
}
} // namespace eval_detail

inline Result evaluate(const PeriodRing& ring, const std::vector<int32_t>& plan,
                       bool signed_mode, const Elem& a_bits, const Elem& beta_bits,
                       unsigned threads, unsigned kernel, unsigned max_levels=0,
                       const Checkpoint* checkpoint=nullptr) {
    using namespace eval_detail;
    if (!threads || threads>128 || kernel>2)
        throw std::invalid_argument("invalid worker count or multiplication method");
    // Full-size Karatsuba calibration becomes superlinear and can cost much
    // more than the NTT itself. Explicit packed mode remains available.
    if (!kernel && ring.p >= (uint32_t(1)<<20)) kernel = 2;
    Reader in(plan);
    unsigned level_count = in.count(), bulk_count = in.count(), seam_count = in.count();
    const int resume = checkpoint ? checkpoint->resume_idx : -1;
    if (resume < -1 || (resume >= 0 && unsigned(resume) >= level_count) ||
        (max_levels && resume >= 0 && unsigned(resume) >= max_levels))
        throw std::invalid_argument("checkpoint level outside requested schedule");
    Result result;
    result.scheduled = in.count();
    result.kernel = signed_mode ? 2 : kernel;
    if (a_bits.is_scalar() && !a_bits.scalar) {
        result.sign = beta_bits.is_scalar() && !beta_bits.scalar;
        result.complete = true;
        return result;
    }
    auto aux_fwd = ring.aux_forward.load(), aux_inv = ring.aux_inverse.load();
    const auto bulk_recipes = recipes(in,bulk_count,4);
    const auto seam_recipes = recipes(in,seam_count,6);
    unsigned mask = signed_mode ? 7 : 1;
    if (!ring.ntt.max_terms(mask))
        throw std::invalid_argument("period exceeds the single-prime reconstruction bound");
    unsigned h = (ring.n-1)/2, D = h+1;
    Elem a = signed_mode ? ring.lift(a_bits) : a_bits;
    Elem b = signed_mode ? ring.lift(beta_bits) : beta_bits;
    result.products += signed_mode ? 2*(!a_bits.is_scalar()+!beta_bits.is_scalar()) : 0;
    Slots letters{a,b,ring.frob(a,h),ring.frob(b,h),ring.frob(a,2*h),ring.frob(b,2*h)};
    bool packed_binary = !signed_mode && kernel == 1;
    if (!signed_mode && !kernel && !a.is_scalar() && !b.is_scalar()) {
        const auto costs = support_costs(ring.ntt,ring.p);
        packed_binary = costs.packed <= 2*costs.forward + costs.mac + costs.inverse;
    }
    Slots local;
    if (resume != 0) {
        Slots bulk_letters;
        for (size_t j=0; j<4; ++j) bulk_letters.push_back(ring.frob(letters[j],1));
        local = weights(ring,bulk_letters,bulk_recipes,mask,threads,result.products,packed_binary);
    }
    std::map<unsigned,Slots> blocks;
    unsigned last = 0;
    const char* trace_env = std::getenv("WD_TRACE_LEVELS");
    bool tracing = trace_env && std::string_view(trace_env) == "1";
    for (unsigned level=0; level<level_count; ++level) {
        auto start = Clock::now();
        Level rec;
        rec.length = in.count();
        unsigned l = in.count(), r = in.count();
        rec.live = in.count();
        // The append chain only references the one-letter block and its
        // immediate predecessor. Rebuild level zero when restoring a later
        // block. Advance over older rows without allocating or executing them.
        if (resume >= 0 && level <= unsigned(resume) && (level || resume == 0)) {
            for (unsigned i=0; i<rec.live; ++i)
                in.skip(size_t(in.count()) * (rec.length == 1 ? 1 : 2));
            if (level == unsigned(resume)) {
                blocks.emplace(rec.length,checkpoint->read(level,rec.live,ring.n,mask));
                last = rec.length;
                result.peak_live = std::max<uint64_t>(result.peak_live,rec.live);
                if (max_levels && level+1 == max_levels) {
                    result.forward += ring.aux_forward.load()-aux_fwd;
                    result.inverse += ring.aux_inverse.load()-aux_inv;
                    return result;
                }
            }
            continue;
        }
        Slots output;
        if (rec.length == 1) {
            output.resize(rec.live);
            for (auto& e : output) {
                unsigned num = in.count();
                for (unsigned k=0;k<num;++k) ring.add_scaled(e,local.at(in.count()),1,mask);
            }
            intern_values(output);
            local.clear();
        } else {
            if (l+r!=rec.length || !l || !r) throw std::invalid_argument("invalid schedule split");
            Rows rows(rec.live);
            for (auto& row : rows) {
                unsigned num = in.count();
                row.reserve(num);
                for (unsigned j=0;j<num;++j) {
                    int i0 = in.get(), i1 = in.get();
                    row.emplace_back(i0,i1);
                }
            }
            output = contract(ring,rows,blocks.at(l),blocks.at(r),l,mask,threads,
                              kernel,rec,result.kernel);
            // The binary addition chain references only the previous block
            // and the persistent one-letter block after this level.
            if (l!=1) blocks.erase(l);
            if (r!=l && r!=1) blocks.erase(r);
        }
        blocks.emplace(rec.length,std::move(output));
        if (checkpoint && (resume < 0 || level > unsigned(resume)))
            checkpoint->write(level, blocks.at(rec.length));
        last = rec.length;
        result.peak_live = std::max<uint64_t>(result.peak_live,rec.live);
        result.forward += rec.forward;
        result.inverse += rec.inverse;
        result.products += rec.products;
        rec.seconds = std::chrono::duration<double>(Clock::now()-start).count();
        result.levels.push_back(rec);
        if (tracing) trace_level(ring,rec);
        if (max_levels && level+1>=max_levels) {
            result.forward += ring.aux_forward.load()-aux_fwd;
            result.inverse += ring.aux_inverse.load()-aux_inv;
            return result;
        }
    }
    if (last != h-1) throw std::invalid_argument("schedule length does not match ring degree");
    Slots seam = weights(ring,letters,seam_recipes,mask,threads,result.products,packed_binary);
    intern_values(seam);
    const auto& terminal = blocks.at(last);
    Slots terms;
    Rows wires(signed_mode ? 2 : 1);
    unsigned count = in.count();
    for (unsigned k=0;k<count;++k) {
        unsigned slot = in.count(), val = in.count();
        int recipe = in.get(), ai = in.get(), bi = in.get();
        Elem term;
        if (ai>=0) term = terminal.at(ai);
        if (slot && !val) {
            term = ring.scale(term,2,mask);
            if (bi>=0) ring.add_scaled(term,terminal.at(bi),1,mask);
        }
        wires.at(slot).emplace_back(recipe,static_cast<int>(terms.size()));
        terms.push_back(term);
    }
    in.finish();
    intern_values(terms);
    Level terminal_record;
    Slots sums = contract(ring,wires,seam,terms,0,mask,threads,kernel,terminal_record,result.kernel,true);
    result.products += terminal_record.products;
    result.forward += terminal_record.forward + ring.aux_forward.load()-aux_fwd;
    result.inverse += terminal_record.inverse + ring.aux_inverse.load()-aux_inv;
    for (const auto& e : sums)
        if (!e.is_scalar()) throw std::logic_error("terminal failed scalar descent");
    result.q = (-static_cast<int>(sums[0].scalar)) & mask;
    if (signed_mode) {
        result.t = (-static_cast<int>(sums[1].scalar)) & mask;
        if ((result.t - D*result.q) & 1) throw std::logic_error("odd divided-moment numerator");
        unsigned sign = ((D & 1) ? -1 : 1)*((D+1)*result.q-result.t) & 3;
        if (sign==2) throw std::logic_error("invalid Walsh residue");
        result.sign = sign == 3 ? -1 : static_cast<int>(sign);
    } else result.sign = result.q;
    result.complete = true;
    return result;
}
} // namespace wd
