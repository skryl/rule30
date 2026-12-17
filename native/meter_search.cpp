// Find a three-site repetition code on the third Meter append.
// Each bit lane follows its own exact Rule 30 cone. A lane is discarded
// as soon as its boundary would invalidate the supplied western clock.
#include "simd.hpp"
#include <array>
#include <iostream>

namespace {
using simd::U;
constexpr unsigned period = 0x13d6, prefix = 0x33;
constexpr int fixed = 7, free_bits = 26, cells = 63, laps = 2;
constexpr int count = 1 << free_bits;
using Map = std::vector<U>;

template<class V>
__attribute__((always_inline)) inline void classify(Map &send, Map &hold) {
    constexpr int width = sizeof(V)*8;
    std::array<int, free_bits> sites{};
    for (int i=0; i<free_bits; ++i) sites[i] = i+fixed;
    V initial[cells]{}, row[cells], valid{};
    int low = 0;
    simd::initialize(initial, sites, low, valid);
    for (int j=0; j<fixed; ++j)
        if (prefix>>j & 1) initial[j] = ~V{};

    for (int base=0; base<count; base+=width) {
        std::memcpy(row, initial, sizeof(row));
        for (int i=low; i<free_bits; ++i)
            if (base>>i & 1) row[i+fixed] = ~V{};
        V live = valid;
        for (int t=0; t<26*laps; ++t) {
            const bool west = period >> ((12+t)%13) & 1;
            if (t%26==0) live &= row[4];
            if (!west) live &= ~row[0];
            V left = west ? ~V{} : V{};
            for (int i=0; i<cells-1-t; ++i) {
                const V old = row[i];
                row[i] = left ^ (old | row[i+1]);
                left = old;
            }
        }
        // Demand the exact cancellable send state. Keep two silent
        // endpoints with their own infinite lock certificates.
        V yes = live, quiet1 = live, quiet2 = live;
        for (int i=0; i<11; ++i) {
            yes    &= (0x523 >> i & 1) ? row[i] : ~row[i];
            quiet1 &= (0x153 >> i & 1) ? row[i] : ~row[i];
            quiet2 &= (0x3d3 >> i & 1) ? row[i] : ~row[i];
        }
        const V no = quiet1 | quiet2;
        std::memcpy(send.data()+base/64, &yes, sizeof(yes));
        std::memcpy(hold.data()+base/64, &no, sizeof(no));
    }
}

void scalar(Map &s, Map &h) { classify<U>(s,h); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
void avx2(Map &s, Map &h) { classify<simd::V256>(s,h); }
__attribute__((target("avx512f,popcnt")))
void avx512(Map &s, Map &h) { classify<simd::V512>(s,h); }
#else
auto avx2 = scalar, avx512 = scalar;
#endif

inline bool has(const Map &m, int i) { return m[i/64] >> (i%64) & 1; }
}

int main(int argc, char **argv) try {
    if (argc>2) throw std::invalid_argument("usage: meter_search [auto|scalar|avx2|avx512]");
    std::string backend = argc>1 ? argv[1] : "auto";
    auto search = simd::select_backend(backend, scalar, avx2, avx512);
    Map send(count/64), hold(count/64);
    search(send,hold);
    unsigned hits = 0;
    for (int w=0; w<count/64; ++w) {
        for (U active=send[w]; active; active&=active-1) {
            const int i = 64*w + __builtin_ctzll(active);
            for (int k=0; k<=free_bits-3; ++k) {
                if ((i>>k & 7)!=7) continue;
                const int base = i ^ (7<<k);
                if (!has(hold,base)) continue;
                bool ok = true;
                for (int bit=1; bit<=4; bit*=2) {
                    ok &= has(send,i ^ (bit<<k));
                    ok &= has(hold,base | (bit<<k));
                }
                if (!ok) continue;
                ++hits;
                if (hits<=8)
                    std::cout << "sites " << k+fixed+1 << ".." << k+fixed+3
                              << " base 0x" << std::hex << ((U(base)<<fixed)|prefix)
                              << std::dec << '\n';
            }
        }
    }
    std::cout << backend << " headers " << count << " codes " << hits << '\n';
    return hits ? 0 : 1;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
