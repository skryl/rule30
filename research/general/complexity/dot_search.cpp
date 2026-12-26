// Four instructions after a population-plus-dot test. The two trajectories
// must agree on every wait and *both* entries of each live instruction.
// Build and run from the repository root as described in DOT_PROGRAM.md.
#include "../../../native/simd.hpp"
#include <array>
#include <iostream>

namespace {
using simd::U;
struct Card { U word{}; int waits{}; };
std::array<Card,256> cards;
constexpr int limit = 52;

int result(int s, int a, int b, int d, int w) {
    for (int j = 0; j < w; ++j) {
        d ^= a | b;
        b ^= s | a;
        s ^= 1;
        a ^= 1;
    }
    return d ^ (s & (a == b));
}

template<class V>
__attribute__((always_inline)) inline void scan() {
    constexpr int lanes = sizeof(V)/sizeof(U);
    // The eastern 37 cells are three phases of existing register panels.
    // At time 453 all sixteen cells immediately west are free.
    for (U base : {0xace0a6642ULL, 0x1bce0a6642ULL, 0x19ce0a6642ULL}) {
        for (int lo = 0; lo < (1<<16); lo += lanes) {
            U p[lanes], row[2][limit+1][lanes], valid[limit+1][lanes];
            for (int i = 0; i < lanes; ++i)
                p[i] = base | (U(lo+i)<<37);
            V normal;
            std::memcpy(&normal, p, sizeof(V));
            V zero = normal, known = ~V{};
            for (int j = 0; j < limit; ++j) {
                // On a positive count the alternating history lasts at least
                // 52 ticks. On zero only five incoming trits are required.
                normal ^= (normal<<1) | (normal<<2) | U(j%2 ? 3 : 1);
                V a = zero<<1, b = zero<<2;
                if (j < 5) {
                    zero ^= a | b | U(j == 3 ? 3 : 0);
                } else {
                    V ka = known<<1, kb = known<<2;
                    known &= (ka & kb) | (a & ka) | (b & kb);
                    zero = (zero ^ (a | b)) & known;
                }
                std::memcpy(row[0][j+1], &zero, sizeof(V));
                std::memcpy(row[1][j+1], &normal, sizeof(V));
                std::memcpy(valid[j+1], &known, sizeof(V));
            }
            for (int i = 0; i < lanes; ++i) {
                auto bit = [&](int branch, int t, int k) {
                    return int((row[branch][t][i]>>k) & 1);
                };
                auto certified = [&](int t, int k) { return (valid[t][i]>>k) & 1; };
                if (!certified(28,40) || bit(0,28,40) || !bit(1,28,40)) continue;
                int t = 28, program = 0, waits = 0, j = 0;
                for (; j < 4; ++j) {
                    int k = 40+3*j;
                    if (t > limit || ((valid[t][i]>>(k+1))&7) != 7) break;
                    int w = 0;
                    while (t+w < limit && certified(t+w,k-1) &&
                           bit(0,t+w,k-1) && bit(1,t+w,k-1)) ++w;
                    if (t+w > limit || w >= 16 || !certified(t+w,k-1) ||
                        bit(0,t+w,k-1) || bit(1,t+w,k-1)) break;
                    auto entry = [&](int r, int s) {
                        return result(s,bit(r,t,k+1),bit(r,t,k+2),bit(r,t,k+3),w);
                    };
                    if (entry(0,0) != entry(1,0) || entry(0,1) != entry(1,1)) break;
                    program = 4*program + 2*entry(0,0) + entry(0,1);
                    waits |= w<<(4*j);
                    t += w+2;
                }
                if (j == 4 && !cards[program].word) cards[program] = {p[i], waits};
            }
        }
    }
}

void scalar() { scan<U>(); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2() { scan<simd::V256>(); }
__attribute__((target("avx512f"))) void avx512() { scan<simd::V512>(); }
#else
void avx2() { scalar(); }
void avx512() { scalar(); }
#endif
}

int main(int argc, char **argv) {
    std::string name = argc > 1 ? argv[1] : "auto";
    simd::select_backend(name,scalar,avx2,avx512)();
    for (int j = 0; j < 256; ++j) {
        if (!cards[j].word) { std::cerr << "missing program " << j << '\n'; return 1; }
        std::cout << j << ' ' << cards[j].word << ' ' << cards[j].waits << '\n';
    }
}
