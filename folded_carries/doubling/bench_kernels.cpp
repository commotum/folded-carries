// g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -pthread bench_kernels.cpp -o /tmp/wdbench
#include "kernels.hpp"

#include <array>
#include <chrono>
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
        if (limit!=32) throw std::logic_error("unexpected batch bound");
        for (unsigned i=0;i<33;++i) {
            plan.symmetric_mac(acc,freq,freq,i%limit==0);
            if ((i+1)%limit==0 || i==32) plan.symmetric_inverse_add(acc,result,7);
        }
        for (std::size_t i=0;i<p;++i)
            if (result[i]!=((33*49*(p-(i ? 2 : 1)))&7))
                throw std::logic_error("mod-8 batch-boundary reconstruction failed");
        std::cout<<"checked all "<<p<<" signed coefficients after 32+1 full-amplitude products\n";
    }
}
}
int main(int argc,char** argv) {
    try {
        std::cout<<"compiler="<<__VERSION__<<" threads=1 forwards=16 products=16 inverses=4"<<std::endl;
        if (argc==1) for (std::size_t p:{19991,200003,2000003}) benchmark(p);
        for (int i=1;i<argc;++i) benchmark(std::stoull(argv[i]));
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n'; return 1;
    }
}
