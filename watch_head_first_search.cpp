// Optional offline spacer search for WatchHeadFirstRow.lean. No candidate
// is certified by this program. Check every returned seed on a full cone.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#if defined(__AVX512VBMI2__)
#include <immintrin.h>
#endif

namespace {
using Word = std::uint64_t;
constexpr int horizon = 38000;
constexpr unsigned core = 0xabf1de4;
constexpr unsigned clockBits = 958;
constexpr unsigned valid = 0x4646;
constexpr unsigned stable[] = {164,420,676,1188,1700,2212,2724,3236,3748,4260,4516,
                                4772,5284,5796,6052,6308,6564,6820,7332,7844,8100};
std::array<bool,8192> closed{};

constexpr Word high(int age) {
    Word x = 55ULL << 17;
    for (int t = 0; t < 1+4*age; ++t)
        x ^= (x >> 1) | (x >> 2);
    return x;
}

// Grow the positive-site word, keeping only the suffix of the board
// that can still reach the observer. At the left edge a zero clock bit
// requires a zero on site 1. Otherwise the stationary detector has fired.
inline void tick(Word* x, int words, Word pulse) {
#if defined(__AVX512VBMI2__)
    auto prev = _mm512_set1_epi64(pulse << 63);
    for (int i = 0; i < words; i += 8) {
        auto a = _mm512_load_si512(x+i);
        auto b = _mm512_loadu_si512(x+i+1);
        auto before = _mm512_alignr_epi64(a,prev,7);
        auto left = _mm512_shldi_epi64(a,before,1);
        auto right = _mm512_shrdi_epi64(a,b,1);
        _mm512_store_si512(x+i,_mm512_xor_si512(left,_mm512_or_si512(a,right)));
        prev = a;
    }
#else
    for (int i = 0; i < words; ++i) {
        Word a = x[i];
        x[i] = ((a<<1)|pulse) ^ (a|(a>>1)|(x[i+1]<<63));
        pulse = a>>63;
    }
#endif
}

struct Edit {
    int tick = -1;
    int ray = 0;
};

// Positive return values are first reports. Negative values give a
// certificate time. Zero discards an early contact or an unresolved run.
int replay(int n, Word u, Word source, int guard = 0, Edit edit = {}) {
    alignas(64) Word x[horizon/64+32]{};
    Word y = u | (source << n);
    x[0] = (y << 28) | core;
    x[1] = y >> 36;
    for (int t = 0; t < horizon; ++t) {
        Word c = (clockBits >> (t%10)) & 1;
        if (!c && (x[0]&1)) return t;
        if (t%10 == 0 && closed[x[0]&8191]) return -t;
        if (t < guard && t%20 == 0) {
            unsigned w = (x[0]>>28)&255;
            if ((w&127) == 89 || w == 57) return 0;
        }
        if (edit.tick == t) {
            int k = t+edit.ray-1;
            x[k/64] ^= Word(1) << (k%64);
        }
        tick(x,1+std::min(t+n+51,horizon-t+36)/64,c);
    }
    return 0;
}
}

int main(int argc, char** argv) {
    int n = argc == 2 ? std::atoi(argv[1]) : 17;
    if (n < 4 || n > 25 || argc > 2) {
        std::fprintf(stderr,"usage: %s [spacer-width 4..25]\n",argv[0]);
        return 2;
    }
    for (auto v : stable) closed[v] = true;
    for (unsigned u = 0; u < (1U<<n); ++u) {
        if (!(valid & (1U<<(u%16)))) continue;
        // Require a delayed first contact on 10 and both one-cell controls.
        const int ten = replay(n,u,high(39),14180);
        if (ten <= 14180) continue;
        const int one = replay(n,u,high(7),196);
        if (one <= 196 || replay(n,u,high(7),0,{196,36+n}) >= 0) continue;
        if (replay(n,u,high(39),0,{1540,29+n}) >= 0) continue;
        if (replay(n,u,high(55),1540) <= 1540 || replay(n,u,high(53),12) <= 12) continue;
        if (replay(n,u,high(1)) >= 0 || replay(n,u,high(5)) >= 0 ||
            replay(n,u,high(37)) >= 0) continue;
        if (replay(n,u,high(53),0,{12,36+n}) >= 0) continue;
        std::printf("width %d spacer 0x%x first(1) %d first(10) %d\n",n,u,one,ten);
    }
}
