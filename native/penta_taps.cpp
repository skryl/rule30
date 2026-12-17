// Replay all five one-digit inputs on exact 192-ray Rule 30 suffixes.
// One SIMD lane per input. Every retained bit depends only on rays
// to its right, whose exterior is zero. No tag-table data enters here.
#include "simd.hpp"
#include <iostream>

namespace {
using namespace simd;

template<class V>
__attribute__((always_inline)) inline void trial(int last) {
    constexpr int lanes = sizeof(V)/sizeof(U), origin = 55;
    for (int start = 0; start < 5; start += lanes) {
        U seed[lanes];
        for (int i = 0; i < lanes; ++i) {
            int r = (start+i)%5;
            seed[i] = (U(257) | (U(1) << (2+r))) << origin; // 10 ++ singleton ++ 01
        }
        V x[3]{}, initial[3]{};
        std::memcpy(&x[2], seed, sizeof(V));
        initial[2] = x[2];
        U now = 0;
        for (int n = 0; n <= last; ++n) {
            U unit = U(2048) << (3*n);
            U samples[4][3][lanes], edges[2][3][lanes];
            for (int k = 0; k < 4; ++k) {
                if (k) {
                    U end = 2*k*unit;
                    for (; now < end; ++now) {
                        for (int j = 0; j < 2; ++j)
                            x[j] ^= (x[j] >> 1) | (x[j] >> 2) |
                                    (x[j+1] << 63) | (x[j+1] << 62);
                        x[2] ^= (x[2] >> 1) | (x[2] >> 2);
                    }
                    if (k <= 2) std::memcpy(edges[k-1], x, sizeof(x));
                }
                V v[3];
                std::memcpy(v, k ? x : initial, sizeof(v));
                for (int j = 0; j < 2; ++j)
                    v[j] ^= (v[j] >> 1) | (v[j] >> 2) |
                            (v[j+1] << 63) | (v[j+1] << 62);
                v[2] ^= (v[2] >> 1) | (v[2] >> 2);
                std::memcpy(samples[k], v, sizeof(v));
            }
            for (int i = 0; i < lanes && start+i < 5; ++i) {
                std::cout << start+i << " " << n;
                int prev = 0;
                for (int r = 0; r < 2; ++r) {
                    int limb = 2;
                    U d = seed[i] ^ edges[r][2][i];
                    if (d >> origin) throw std::runtime_error("header not restored");
                    while (!d && limb) d = edges[r][--limb][i];
                    if (!d) throw std::runtime_error("ray outside suffix");
                    int j = 63 - __builtin_clzll(d);
                    int dist = origin + 64*(2-limb) - j;
                    if (dist <= prev) throw std::runtime_error("rays out of order");
                    prev = dist;
                    U mask = 0;
                    for (int k = 0; k < 4; ++k)
                        mask |= ((samples[k][limb][i] >> j) & 1) << k;
                    std::cout << " " << prev << " " << mask;
                }
                std::cout << "\n";
            }
        }
    }
}
void scalar(int last) { trial<U>(last); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(int last) { trial<V256>(last); }
__attribute__((target("avx512f,popcnt"))) void avx512(int last) { trial<V512>(last); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::invalid_argument("usage: penta_taps LAST BACKEND");
    int last = std::stoi(argv[1]);
    if (last < 0 || last > 6) throw std::invalid_argument("last must be 0..6");
    std::string name = argv[2];
    auto run = select_backend(name, scalar, avx2, avx512);
    std::cout << name << "\n";
    run(last);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
