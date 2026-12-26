// Search literal controller masks for an addressed two-target write.
// The right-moving suffix has fixed bit 0 at ray 0 set to one, blank
// rays -1 through -14 and free rays -15 through -32.
#include "simd.hpp"
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>

using simd::U;
constexpr int depth = 32;
constexpr int count = 1 << (depth - 14);

static U word[count], difference[count];
static int rankDepth[count];

static int pin(int d) {
    return 1 << (d - 15);
}

template<class V>
__attribute__((always_inline)) inline void advance(int ticks) {
    constexpr int lanes = sizeof(V) / sizeof(U);
    for (int i = 0; i < count; i += lanes) {
        V block;
        std::memcpy(&block, word+i, sizeof(block));
        for (int t = 0; t < ticks; ++t) {
            block ^= (block >> 1) | (block >> 2);
        }
        std::memcpy(difference+i, &block, sizeof(block));
    }
}

void scalar(int n) { advance<U>(n); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(int n) { advance<simd::V256>(n); }
__attribute__((target("avx512f"))) void avx512(int n) { advance<simd::V512>(n); }
#else
void avx2(int n) { scalar(n); }
void avx512(int n) { scalar(n); }
#endif

// Input bits 0,1 of a mask are p,q. The targets A,B themselves
// must be free. Only the selected bit of the pair can differ at T.
// The rightmost change must be the selected target, which has a low
// eastern guard. The mask ends at the farther target in this search.
static bool candidate(int base, int a, int b) {
    if (a == b || a > depth || b > depth || std::min(a,b) < 17) return false;
    if (base >= (pin(std::max(a,b)) << 1)) return false;
    if (base & (pin(a) | pin(b))) return false;
    U targets = (U(1) << (depth-a)) | (U(1) << (depth-b));
    for (int c = 0; c < 4; ++c) {
        int selected = (c == 0 || c == 3) ? a : b;
        U toggle = U(1) << (depth-selected);
        for (int table : {0, pin(a), pin(b), pin(a) | pin(b)}) {
            int i = base | c | table;
            if (rankDepth[i] != selected || (difference[i] & targets) != toggle ||
                (word[i] & (toggle << 1))) return false;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    for (int mask = 0; mask < count; ++mask) {
        U v = U(1) << depth;
        for (int j = 15; j <= depth; ++j) {
            if (mask & pin(j)) v |= U(1) << (depth-j);
        }
        word[mask] = v;
    }
    std::string engine = argc > 1 ? argv[1] : "auto";
    auto step = simd::select_backend(engine, scalar, avx2, avx512);
    std::printf("%s\n", engine.c_str());
    for (int t : {256,512,1024,2048}) {
        step(t);
        for (int i = 0; i < count; ++i) {
            U d = difference[i] ^= word[i];
            rankDepth[i] = d ? __builtin_clzll(d) - (63-depth) : depth+1;
        }
        for (int i = 0; i < count; i += 4) {
            int a = rankDepth[i], b = rankDepth[i+1];
            if (candidate(i,a,b)) std::printf("%d %d %d %d\n", t,i,a,b);
        }
    }
}
