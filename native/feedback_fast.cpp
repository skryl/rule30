// Sieve for the first update of a rotating NAND queue. All clocks in the
// requested interval share one dependency cone per input. Python replays
// every surviving probe for multiple rotations on the original orbit.
#include "simd.hpp"
#include <algorithm>
#include <iostream>
#include <numeric>
#include <tuple>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using namespace simd;
struct Plan {
    int width = 3, queue = 2, threads = 1, lo = -1, hi = -1;
    std::string backend = "auto";
    std::vector<std::string> left, right;

    explicit Plan(int argc, char **argv) {
        for (int i = 1; i < argc; i += 2) {
            std::string flag = argv[i];
            if (i+1 >= argc) throw std::invalid_argument("missing value for " + flag);
            std::string val = argv[i+1];
            if (flag == "--backend") { backend = val; continue; }
            if (flag == "--left" || flag == "--right") {
                if (val.empty() || val.find_first_not_of("01") != std::string::npos)
                    throw std::invalid_argument("expected a nonempty binary period");
                (flag == "--left" ? left : right).push_back(val);
                continue;
            }
            size_t end = 0;
            int n = std::stoi(val, &end);
            if (end != val.size()) throw std::invalid_argument("expected an integer");
            if (flag == "--queue") queue = n;
            else if (flag == "--width") width = n;
            else if (flag == "--threads") threads = n;
            else if (flag == "--lo") lo = n;
            else if (flag == "--hi") hi = n;
            else throw std::invalid_argument("unknown option " + flag);
        }
        if (queue < 1 || queue > 10 || width < 1 || width > 12 || threads < 1)
            throw std::invalid_argument("expected 1..10 queue, 1..12 width, positive threads");
#ifndef _OPENMP
        if (threads != 1) throw std::invalid_argument("multiple threads require OpenMP");
#endif
        if (left.empty()) left.emplace_back("0");
        if (right.empty()) right.emplace_back("0");
        if (lo == -1) lo = (queue+1)*width;
        if (hi == -1) hi = (queue+2)*width;
        if (lo < 1 || hi < lo || hi > 4096) throw std::invalid_argument("expected 1 <= lo <= hi <= 4096");
    }
};

// A layout uses two distinct codewords for ALL slots, including the
// register. Position k in each word is a probe iff the two bits differ.
using Hit = std::tuple<int,int,int,int,int,U,bool>; // time, left, right, direction, probe, code, exact
using Hits = std::vector<Hit>;

template<class V>
__attribute__((always_inline)) inline void sieve(const Plan &p, int rank, int threads, Hits &hits) {
    constexpr int lanes = sizeof(V) / sizeof(U), batch = 64*lanes;
    const int b = p.width, m = p.queue+1, length = m*b, clocks = p.hi-p.lo+1;
    std::vector<int> ids(2*b);
    std::iota(ids.begin(), ids.end(), 0);
    alignas(64) V bits[24]{};
    V valid;
    int low;
    initialize(bits, ids, low, valid);
    const U blocks = ((U(1)<<(2*b))+batch-1)/batch;
    const U work = p.left.size()*p.right.size()*2*blocks;
    std::vector<Cell<V>> row(length+2*p.hi), masks(clocks*(b+1));
    for (U job = rank; job < work; job += threads) {
        U base = (job%blocks)*batch;
        const int rev = (job/blocks)%2;
        const int r = (job/blocks/2)%p.right.size(), l = job/blocks/2/p.right.size();
        const std::string &left = p.left[l], &right = p.right[r];
        for (int j = low; j < 2*b; ++j) bits[j] = V{}-((base>>j)&1);
        for (int k = 0; k < clocks; ++k) {
            auto dst = masks.data()+k*(b+1);
            dst[b].value = valid;
            for (int j = 0; j < b; ++j)
                dst[j].value = valid & (bits[j]^bits[b+j]);
        }
        // Logical input x stores the register first (bit 0), then head,
        // through the end of the queue. A bit can only survive by matching
        // the SAME probe in every slot, for every possible initial state.
        bool any = true;
        for (int x = 0; x < (1<<m) && any; ++x) {
            const int y = (x>>1) | (((x&3)!=3)<<(m-1));
            for (int j = 0; j < p.hi; ++j) {
                row[p.hi-1-j].value = V{}-U(left[j%left.size()]-'0');
                row[p.hi+length+j].value = V{}-U(right[j%right.size()]-'0');
            }
            for (int slot = 0; slot < m; ++slot) {
                int ofs = (rev ? m-1-slot : slot)*b, code = ((x>>slot)&1)*b;
                for (int j = 0; j < b; ++j) row[p.hi+ofs+j].value = bits[code+j];
            }
            int width = int(row.size());
            V live{};
            for (int t = 1; t <= p.hi; ++t) {
                shrink(row.data(), width);
                if (t < p.lo) continue;
                auto dst = masks.data()+(t-p.lo)*(b+1);
                V exact = dst[b].value;
                for (int j = 0; j < b; ++j) {
                    V wrong{};
                    for (int slot = 0; slot < m; ++slot) {
                        int ofs = (rev ? m-1-slot : slot)*b, code = ((y>>slot)&1)*b;
                        wrong |= row[p.hi-t+ofs+j].value ^ bits[code+j];
                    }
                    exact &= ~wrong;
                    dst[j].value &= ~wrong;
                    live |= dst[j].value;
                }
                dst[b].value = exact;
            }
            any = !empty_mask(live);
        }
        if (!any) continue;
        for (int k = 0; k < clocks; ++k) {
            auto dst = masks.data()+k*(b+1);
            U exact[lanes];
            std::memcpy(exact,&dst[b].value,sizeof(V));
            for (int j = 0; j < b; ++j) {
                U survive[lanes];
                std::memcpy(survive,&dst[j].value,sizeof(V));
                for (int q = 0; q < lanes; ++q)
                    for (U a = survive[q]; a; a &= a-1) {
                        int i = __builtin_ctzll(a);
                        hits.emplace_back(k+p.lo,l,r,rev,j,base+64*q+i,((exact[q]>>i)&1)!=0);
                    }
            }
        }
    }
}

void scalar(const Plan &p,int rank,int threads,Hits &h) { sieve<U>(p,rank,threads,h); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
void avx2(const Plan &p,int rank,int threads,Hits &h) { sieve<V256>(p,rank,threads,h); }
__attribute__((target("avx512f,popcnt")))
void avx512(const Plan &p,int rank,int threads,Hits &h) { sieve<V512>(p,rank,threads,h); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
} // namespace

int main(int argc, char **argv) try {
    Plan p(argc,argv);
    auto run = select_backend(p.backend,scalar,avx2,avx512);
    Hits hits;
#ifdef _OPENMP
    #pragma omp parallel num_threads(p.threads)
    {
        Hits local;
        run(p,omp_get_thread_num(),omp_get_num_threads(),local);
        #pragma omp critical
        hits.insert(hits.end(),local.begin(),local.end());
    }
#else
    run(p,0,1,hits);
#endif
    std::sort(hits.begin(),hits.end());
    std::cout << "{\"backend\":\"" << p.backend << "\",\"hits\":[";
    bool first = true;
    for (auto [t,l,r,rev,j,code,exact] : hits) {
        if (!first) std::cout << ',';
        first=false;
        std::cout << '[' << t << ',' << l << ',' << r << ',' << rev << ',' << j << ',' << code << ',' << exact << ']';
    }
    std::cout << "]}\n";
} catch (const std::exception &e) {
    std::cerr << "feedback_fast: " << e.what() << '\n';
    return 1;
}
