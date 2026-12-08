// g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -pthread bench_kernels.cpp -o /tmp/wdbench
#include "kernels.hpp"

#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>

namespace {
using Clock = std::chrono::steady_clock;
double seconds(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now()-start).count();
}
std::string high_water() {
    std::ifstream status("/proc/self/status");
    std::string line;
    while (std::getline(status,line)) if (line.compare(0,6,"VmHWM:")==0) return line.substr(6);
    return "unavailable";
}

void verify_batches() {
    constexpr std::int64_t p = 20000003;
    constexpr std::int64_t q = wd::kernel_detail::prime;
    const auto cap = wd::NttPlan(p).max_terms(7); // Plans allocate tables lazily.
    if (cap != 5 || 16*5*p > (q-1)/2 || 16*6*p <= (q-1)/2)
        throw std::logic_error("incorrect 10M centered reconstruction bound");
    // Check the actual decoder at the full-size coefficient extremes. Taking
    // raw low bits of a negative field element would be off by one (q % 8 = 1).
    for (std::int64_t value : {16*5*p, -12*5*p, -12*(p-1), -12*(p-2),
                               -(q-1)/2, (q-1)/2}) {
        const auto residue = static_cast<std::uint32_t>((value+q)%q);
        if (wd::kernel_detail::coefficient_bits(residue, 7) != (std::uint64_t(value)&7))
            throw std::logic_error("incorrect centered field decoding");
    }

    // Run the production batcher, MAC, NTT and inverse on small real arrays,
    // using the 10M cap. Generic inputs have all p digits, Gaussian inputs
    // have a zero origin and hence p-1 or p-2 nonzero summands per output.
    const std::size_t small = 251;
    wd::NttPlan plan(small);
    for (bool symmetric : {false, true}) {
        auto forward = symmetric ? &wd::NttPlan::symmetric_forward : &wd::NttPlan::forward;
        auto mac = symmetric ? &wd::NttPlan::symmetric_mac : &wd::NttPlan::mac;
        auto inverse = symmetric ? &wd::NttPlan::symmetric_inverse_add : &wd::NttPlan::inverse_add;
        // The ordinary DC coefficient distinguishes the two lifts of each
        // residue even when both would reproduce the same three low bits.
        for (int digit=0; digit<8; ++digit) {
            wd::Coeff input(small,digit);
            if (symmetric) input[0] = 0;
            wd::Spectrum spectrum;
            (plan.*forward)(input,spectrum);
            const auto dc = wd::kernel_detail::mont(spectrum[0],1);
            const auto count = std::int64_t(small)-int(symmetric);
            const auto expected = count*(digit<4 ? digit : digit-8);
            if (dc != (q+expected)%q)
                throw std::logic_error("incorrect centered forward encoding");
        }
        for (unsigned rhs : {4U, 3U}) {
            wd::Coeff a(small,4), b(small,rhs);
            if (symmetric) a[0] = b[0] = 0;
            wd::Spectrum left, right;
            (plan.*forward)(a,left);
            (plan.*forward)(b,right);
            for (unsigned count : {5U, 6U}) {
                wd::ProductBatch batch(cap);
                wd::Spectrum acc;
                wd::Coeff out;
                std::vector<unsigned> flushed;
                unsigned terms = 0;
                auto flush = [&] {
                    (plan.*inverse)(acc,out,7);
                    flushed.push_back(terms);
                    terms = 0;
                };
                for (unsigned k=0; k<count; ++k)
                    batch.add([&](bool first) {
                        (plan.*mac)(acc,left,right,first);
                        ++terms;
                    }, flush);
                batch.finish(flush);
                const auto expected_batches = count==5 ? std::vector<unsigned>{5}
                                                       : std::vector<unsigned>{5,1};
                if (flushed != expected_batches) throw std::logic_error("wrong inverse batch split");
                const int digit_product = rhs==4 ? 16 : -12;
                for (std::size_t i=0; i<small; ++i) {
                    const std::int64_t nonzero = small - (symmetric ? (i ? 2 : 1) : 0);
                    const auto sum = nonzero*digit_product*count;
                    if (out.at(i) != (std::uint64_t(sum)&7))
                        throw std::logic_error("wrong batched cyclic product");
                }
            }
        }
    }
    std::cout << "Centered decode and both NTT paths passed for batches [5] and [5,1].\n";
}

// A dense (2 x 4) times (4 x 2) contraction. Each operand appears in
// two products, each destination receives four products. The sources are
// distinct origin-zero reflection-symmetric binary polynomials, as in the engine.
void benchmark(std::size_t p) {
    constexpr unsigned inner=4, side=2;
    std::array<wd::Coeff,2*inner*side> operands;
    std::array<wd::Packed,2*inner*side> packed;
    std::array<wd::Packed,side*side> products;
    std::mt19937_64 rng(2903);
    for (auto& operand:operands) {
        operand.resize(p);
        for (std::size_t j=1;j<=p/2;++j) operand[p-j]=operand[j]=rng()&1;
    }
    const auto start=Clock::now();
    for (unsigned i=0;i<operands.size();++i) wd::pack(operands[i],packed[i]);
    wd::Packed scratch;
    for (unsigned i=0;i<side;++i)
        for (unsigned j=0;j<side;++j)
            for (unsigned k=0;k<inner;++k)
                wd::packed_mac(products[i*side+j],packed[i*inner+k],packed[inner*side+k*side+j],p,scratch);
    const double pcl=seconds(start);
    auto planning=Clock::now();
    wd::NttPlan plan(p);
    const double setup=seconds(planning);
    auto run_ntt=[&](bool symmetric) {
        const auto nt=Clock::now();
        auto forward=symmetric ? &wd::NttPlan::symmetric_forward : &wd::NttPlan::forward;
        auto mac=symmetric ? &wd::NttPlan::symmetric_mac : &wd::NttPlan::mac;
        auto inverse=symmetric ? &wd::NttPlan::symmetric_inverse_add : &wd::NttPlan::inverse_add;
        std::array<wd::Spectrum,2*inner*side> spectra;
        for (unsigned i=0;i<operands.size();++i) (plan.*forward)(operands[i],spectra[i]);
        wd::Spectrum acc;
        std::array<wd::Coeff,side*side> outputs;
        for (unsigned i=0;i<side;++i)
            for (unsigned j=0;j<side;++j) {
                for (unsigned k=0;k<inner;++k)
                    (plan.*mac)(acc,spectra[i*inner+k],spectra[inner*side+k*side+j],k==0);
                (plan.*inverse)(acc,outputs[i*side+j],1);
            }
        const double elapsed=seconds(nt);
        wd::Coeff check;
        for (unsigned d=0;d<outputs.size();++d) {
            wd::unpack(products[d],p,check);
            if (check!=outputs[d]) throw std::logic_error("kernel benchmark output mismatch");
        }
        return elapsed;
    };
    const double generic=run_ntt(false), symmetric=run_ntt(true);
    const auto cost=wd::support_costs(plan,p);
    std::cout<<std::fixed<<std::setprecision(6)<<"p="<<p<<" N="<<plan.size()
        <<" packed="<<pcl<<" generic_ntt="<<generic<<" symmetric_ntt="<<symmetric<<" plan_ctor="<<setup
        <<" packed_product="<<cost.packed<<" symmetric_forward="<<cost.forward
        <<" symmetric_inverse="<<cost.inverse<<" symmetric_mac="<<cost.mac<<" VmHWM="<<high_water()<<std::endl;
    if (p==2000003) {
        wd::Coeff high(p,7), result;
        high[0]=0;
        wd::Spectrum freq,acc;
        plan.symmetric_forward(high,freq);
        const auto limit=plan.max_terms(7);
        if (limit!=50) throw std::logic_error("unexpected batch bound");
        for (unsigned i=0;i<51;++i) {
            plan.symmetric_mac(acc,freq,freq,i%limit==0);
            if ((i+1)%limit==0 || i==50) plan.symmetric_inverse_add(acc,result,7);
        }
        for (std::size_t i=0;i<p;++i)
            if (result[i]!=((51*(p-(i ? 2 : 1)))&7))
                throw std::logic_error("mod-8 batch-boundary reconstruction failed");
        std::cout<<"checked all "<<p<<" signed coefficients after 50+1 products\n";
    }
}
}
int main(int argc,char** argv) {
    try {
        if (argc==2 && std::string(argv[1])=="--verify-batches") {
            verify_batches();
            return 0;
        }
        std::cout<<"compiler="<<__VERSION__<<" threads=1 forwards=16 products=16 inverses=4"<<std::endl;
        if (argc==1) for (std::size_t p:{19991,200003,2000003}) benchmark(p);
        for (int i=1;i<argc;++i) benchmark(std::stoull(argv[i]));
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n'; return 1;
    }
}
