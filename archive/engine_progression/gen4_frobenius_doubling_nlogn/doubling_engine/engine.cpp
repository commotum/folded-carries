#include "evaluator.hpp"

#include <atomic>
#include <fstream>
#include <iomanip>
#include <mutex>
#include <sstream>
#include <string>

namespace {
thread_local std::string error;
thread_local std::string report;

static_assert(sizeof(size_t) >= 8, "the native engine requires 64-bit extents");

size_t peak_rss_kib() {
    std::ifstream status("/proc/self/status");
    std::string line;
    while (std::getline(status, line)) {
        if (line.compare(0, 6, "VmHWM:") == 0)
            return std::stoull(line.substr(6));
    }
    return 0;
}

struct Handle {
    wd::PeriodRing ring;
    unsigned threads, backend;
    std::vector<int32_t> plans[2];
    wd::Result last;
    bool last_signed = false;
    int resumed_level_idx = -1;
    std::mutex mutex;
    Handle(uint32_t n, uint32_t p, uint32_t t, uint32_t gen, unsigned threads, unsigned backend)
        : ring(n, p, t, gen), threads(threads), backend(backend) {}
};

wd::Coeff unpack_bits(const uint8_t* bytes, uint32_t n) {
    if (!bytes) throw std::invalid_argument("missing field input");
    wd::Coeff bits(n);
    for (size_t i = 0; i < n; ++i) bits[i] = (bytes[i/8] >> (i%8)) & 1;
    return bits;
}

bool zero_bits(const uint8_t* bytes, uint32_t n) {
    if (!bytes) throw std::invalid_argument("missing field input");
    const size_t whole = n / 8;
    const unsigned tail = (1U << (n % 8)) - 1U;
    return std::all_of(bytes, bytes + whole, [](uint8_t byte) { return !byte; })
        && (!tail || !(bytes[whole] & tail));
}

void pack_bits(const wd::Coeff& bits, uint8_t* bytes) {
    std::fill_n(bytes, (bits.size()+7)/8, uint8_t(0));
    for (size_t i = 0; i < bits.size(); ++i) bytes[i/8] |= bits[i] << (i%8);
}

template<class F> int checked(void* ptr, F action) noexcept {
    try {
        if (!ptr) throw std::invalid_argument("null engine handle");
        Handle& h = *static_cast<Handle*>(ptr);
        std::lock_guard<std::mutex> lock(h.mutex);
        action(h);
        error.clear();
        return 0;
    } catch (const std::exception& e) {
        error = e.what();
    } catch (...) {
        error = "unknown native engine failure";
    }
    return -1;
}
}

extern "C" {
const char* wd_error() noexcept { return error.c_str(); }

// NttPlan's constructor computes extents and digit constants. Tables and
// spectra are lazy, so the dry run can inspect the target machine's ABI.
int wd_ntt_layout(uint32_t p, size_t* values) noexcept {
    try {
        if (!values) throw std::invalid_argument("missing layout output");
        wd::NttPlan plan(p);
        values[0] = plan.size();
        values[1] = plan.size()/2;
        values[2] = plan.max_terms(1);
        values[3] = plan.max_terms(7);
        error.clear();
        return 0;
    } catch (const std::exception& e) {
        error = e.what();
    } catch (...) { error = "unknown native layout failure"; }
    return -1;
}

void* wd_create(uint32_t n, uint32_t type, uint32_t gen, uint32_t threads, uint32_t backend) noexcept {
    try {
        uint64_t p = uint64_t(type)*n + 1;
        if (p > (uint64_t(1)<<29) || n < 5 || !(n&1) || !type || (type&1))
            throw std::invalid_argument("unsupported period dimensions");
        if (!threads || threads > 128 || backend > 2)
            throw std::invalid_argument("invalid worker count or support backend");
        auto* h = new Handle(n, uint32_t(p), type, gen, threads, backend);
        error.clear();
        return h;
    } catch (const std::exception& e) {
        error = e.what();
    } catch (...) { error = "unknown native engine creation failure"; }
    return nullptr;
}

void wd_destroy(void* ptr) noexcept { delete static_cast<Handle*>(ptr); }

int wd_set_plan(void* ptr, int mode, const int32_t* words, size_t count) noexcept {
    return checked(ptr, [&](Handle& h) {
        if ((mode != 0 && mode != 1) || !words || !count)
            throw std::invalid_argument("empty or invalid evaluation plan");
        if (count > h.plans[mode].max_size()) throw std::length_error("evaluation plan too large");
        h.plans[mode].assign(words, words+count);
    });
}

int wd_evaluate_checkpoint(void* ptr, int mode, const uint8_t* a, const uint8_t* y,
                           int max_levels, int* sign, int* q, int* t,
                           int resume_idx, wd::CheckpointIO io) noexcept {
    return checked(ptr, [&](Handle& h) {
        if ((mode != 0 && mode != 1) || !sign || !q || !t || !max_levels || max_levels < -1)
            throw std::invalid_argument("invalid evaluation arguments");
        const auto& plan = h.plans[mode];
        wd::Result r;
        wd::Checkpoint checkpoint{resume_idx, io};
        if (zero_bits(a, h.ring.n)) {
            r.sign = zero_bits(y, h.ring.n);
            r.complete = true;
        } else {
            if (plan.empty()) throw std::invalid_argument("missing evaluation schedule");
            auto aa = h.ring.make(unpack_bits(a, h.ring.n), 1);
            auto beta = h.ring.make(unpack_bits(y, h.ring.n), 1);
            r = wd::evaluate(h.ring, plan, mode, aa, beta, h.threads, h.backend,
                             max_levels < 0 ? 0 : unsigned(max_levels), io ? &checkpoint : nullptr);
        }
        if (max_levels < 0 && !r.complete) throw std::logic_error("incomplete transfer");
        *sign = r.sign; *q = r.q; *t = r.t;
        h.last = std::move(r);
        h.last_signed = mode;
        h.resumed_level_idx = resume_idx;
    });
}

int wd_evaluate(void* ptr, int mode, const uint8_t* a, const uint8_t* y,
                int max_levels, int* sign, int* q, int* t) noexcept {
    return wd_evaluate_checkpoint(ptr, mode, a, y, max_levels, sign, q, t, -1, nullptr);
}

int wd_covariance(void* ptr, const uint8_t* a, const uint8_t* y, const uint8_t* c,
                  uint8_t* ap, uint8_t* yp) noexcept {
    return checked(ptr, [&](Handle& h) {
        if (!ap || !yp) throw std::invalid_argument("missing covariance outputs");
        const auto n = h.ring.n;
        auto pair = h.ring.covariance(unpack_bits(a,n), unpack_bits(y,n), unpack_bits(c,n));
        pack_bits(pair.first, ap);
        pack_bits(pair.second, yp);
    });
}

const char* wd_stats(void* ptr) noexcept {
    const int code = checked(ptr, [&](Handle& h) {
        auto& r = h.last;
        uint64_t bulk_scheduled = 0, bulk_products = 0;
        for (const auto& level : r.levels) {
            bulk_scheduled += level.scheduled;
            bulk_products += level.products;
        }
        std::ostringstream s;
        s << std::setprecision(9) << "{\"n\":" << h.ring.n << ",\"p\":" << h.ring.p
          << ",\"t\":" << h.ring.t << ",\"threads\":" << h.threads
          << ",\"signed_mode\":" << (h.last_signed ? "true" : "false")
          << ",\"resumed_level_idx\":" << h.resumed_level_idx
          << ",\"complete\":" << (r.complete ? "true" : "false")
          << ",\"backend\":\"" << (r.kernel == 2 ? "ntt" : (r.kernel == 1 ? "packed" : "none"))
          << "\",\"bulk_scheduled\":" << bulk_scheduled << ",\"bulk_products\":" << bulk_products
          << ",\"scheduled_products\":" << r.scheduled << ",\"executed_products\":" << r.products
          << ",\"forward_ntts\":" << r.forward << ",\"inverse_ntts\":" << r.inverse
          << ",\"lifetime_forward_ntts\":" << h.ring.ntt.calls_forward.load()
          << ",\"lifetime_inverse_ntts\":" << h.ring.ntt.calls_inverse.load()
          << ",\"peak_live\":" << r.peak_live << ",\"peak_rss_kib\":" << peak_rss_kib()
          << ",\"levels\":[";
        bool comma = false;
        for (const auto& level : r.levels) {
            if (comma) s << ',';
            comma = true;
            s << "{\"length\":" << level.length << ",\"live\":" << level.live
              << ",\"backend\":\"" << (level.kernel == 2 ? "ntt" : level.kernel == 1 ? "packed" : "none") << "\""
              << ",\"scheduled\":" << level.scheduled << ",\"products\":" << level.products
              << ",\"forward_ntts\":" << level.forward << ",\"inverse_ntts\":" << level.inverse
              << ",\"seconds\":" << level.seconds << '}';
        }
        s << "]}";
        report = s.str();
    });
    return code ? nullptr : report.c_str();
}
}
