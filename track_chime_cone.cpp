// Exact 128-ray suffixes for four rows, each paired with one diagnostic
// copy. The leftmost retained ray is -112. The region east of ray 15
// is zero. These rays evolve without any dependence on the discarded west.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr int count = 4, width = 96;
constexpr U allowed = 0x2850228044088000ULL;
struct Band {
    U lo[2*count]{}, hi[2*count]{};
    bool read(int lane, int k) const {
        return ((k < 64 ? lo[lane] : hi[lane]) >> (k%64)) & 1;
    }
    void flip(int lane, int k) {
        (k < 64 ? lo[lane] : hi[lane]) ^= U(1) << (k%64);
    }
    void restore(int lane) {
        lo[lane+count] = lo[lane];
        hi[lane+count] = hi[lane];
    }
};

template<class V>
__attribute__((always_inline)) inline void ticks(Band &state, U n) {
    constexpr int groups = 2*count*sizeof(U)/sizeof(V);
    V lo[groups], hi[groups];
    std::memcpy(lo,state.lo,sizeof(lo));
    std::memcpy(hi,state.hi,sizeof(hi));
    for (U t = 0; t < n; ++t) {
        for (int j = 0; j < groups; ++j) {
            lo[j] ^= (lo[j] >> 1) | (lo[j] >> 2) | (hi[j] << 63) | (hi[j] << 62);
            hi[j] ^= (hi[j] >> 1) | (hi[j] >> 2);
        }
    }
    std::memcpy(state.lo,lo,sizeof(lo));
    std::memcpy(state.hi,hi,sizeof(hi));
}
void scalar(Band &s, U n) { ticks<U>(s,n); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(Band &s, U n) { ticks<V256>(s,n); }
__attribute__((target("avx512f,popcnt"))) void avx512(Band &s, U n) { ticks<V512>(s,n); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
}

int main(int argc, char **argv) try {
    if (argc != 2) throw std::invalid_argument("expected a SIMD backend name");
    std::string name = argv[1];
    auto advance = select_backend(name,scalar,avx2,avx512);
    Band state;
    for (int j = 0; j < count; ++j) {
        if (!(std::cin >> state.lo[j] >> state.hi[j]))
            throw std::invalid_argument("four packed seeds required");
        state.restore(j);
    }
    std::cout << name << std::endl;
    U now = 0;
    int primary;
    while (std::cin >> primary) {
        std::array<U,count> times;
        std::array<int,count> order;
        std::array<std::string,2*count> traces;
        for (int j = 0; j < count; ++j) {
            if (!(std::cin >> times[j])) throw std::invalid_argument("four epochs required");
            order[j] = j;
            if (primary>0) state.restore(j);
        }
        // Negative modes use the same exact suffixes, without edits.
        // -1 reads a vertical from the supplied ray. -2 reads that
        // ray at three distinct times, sorted across all four rows.
        std::array<int,count> lags{};
        if (primary<0) {
            for (auto &lag : lags)
                if (!(std::cin >> lag) || lag<0 || lag>=width)
                    throw std::invalid_argument("bad ray index");
        }
        if (primary==-2) {
            using Appointment = std::pair<U,int>;
            std::array<Appointment,3*count> events;
            for (int j=0;j<count;++j) {
                U q;
                if (!(std::cin >> q)) throw std::invalid_argument("missing interval");
                for (int h=0;h<3;++h) events[3*j+h] = {times[j]+2*h*q,j};
            }
            std::sort(events.begin(),events.end());
            for (auto [t,j] : events) {
                if (t<now) throw std::invalid_argument("overlapping samples");
                advance(state,t-now);
                now=t;
                traces[j] += state.read(j,111-lags[j]) ? '1' : '0';
            }
            for (int j=0;j<count;++j) std::cout << traces[j] << '\n';
            std::cout.flush();
            continue;
        }
        std::sort(order.begin(),order.end(),[&](int a, int b){return times[a]<times[b];});
        for (int begin = 0; begin < count;) {
            int end = begin+1;
            U t = times[order[begin]];
            while (end < count && times[order[end]] == t) ++end;
            if (t < now) throw std::invalid_argument("windows overlap");
            advance(state,t-now);
            unsigned history[count]{};
            bool edited[count]{};
            for (int u = 0; u < width; ++u) {
                const int k = 111-u; // site t-1 at time t+u
                for (int r = begin; r < end; ++r) {
                    int j = order[r];
                    if (primary<0) {
                        if (u+lags[j]<width)
                            traces[j] += state.read(j,k-lags[j]) ? '1' : '0';
                        continue;
                    }
                    bool bit = state.read(j,k);
                    traces[j] += bit ? '1' : '0';
                    traces[j+count] += state.read(j+count,k) ? '1' : '0';
                    history[j] = (history[j] >> 1) | (unsigned(bit) << 5);
                    if (primary && !edited[j] && u >= 5 && !((allowed >> history[j]) & 1)) {
                        state.flip(j+count,k);
                        edited[j] = true;
                    }
                }
                advance(state,1);
            }
            now = t+width;
            begin = end;
        }
        for (int j=0;j<(primary<0 ? count : 2*count);++j) std::cout << traces[j] << '\n';
        std::cout.flush();
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
