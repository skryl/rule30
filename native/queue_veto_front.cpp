// Exhaust the rank period on four 128-site moving strips in parallel.
// Each input is the nonnegative-site part of the post-train row.
// In these checks the west is blank and the east ends before +64.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#if defined(__AVX512VBMI2__) && defined(__AVX512VL__)
#include <immintrin.h>
#endif

using U = std::uint64_t;
using Lane = std::array<U, 4>;
struct Window { Lane west, east; };

static Window advance(Window w, U count) {
#if defined(__AVX512VBMI2__) && defined(__AVX512VL__)
    auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(w.west.data()));
    auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(w.east.data()));
    for (U t = 0; t < count; ++t) {
        const auto a = _mm256_shrdi_epi64(x, y, 1);
        const auto b = _mm256_shrdi_epi64(x, y, 2);
        x = _mm256_xor_si256(x, _mm256_or_si256(a, b));
        y = _mm256_xor_si256(y, _mm256_or_si256(_mm256_srli_epi64(y, 1),
                                                _mm256_srli_epi64(y, 2)));
    }
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(w.west.data()), x);
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(w.east.data()), y);
#else
    for (U t = 0; t < count; ++t)
        for (unsigned i = 0; i < 4; ++i) {
            auto& x = w.west[i];
            auto& y = w.east[i];
            x ^= (x >> 1) | (x >> 2) | (y << 63) | (y << 62);
            y ^= (y >> 1) | (y >> 2);
        }
#endif
    return w;
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "16" && std::string(argv[1]) != "32")) {
        std::cerr << "usage: queue_veto_front 16|32 < four_release_words\n";
        return 2;
    }
    const U half = U(2) << std::stoi(argv[1]);
    Window start{};
    for (U& a : start.east)
        if (!(std::cin >> a) || !a) return 2;
    const Window peak = advance(start, half);
    const Window end = advance(peak, half);
    for (unsigned i = 0; i < 4; ++i) {
        if (peak.east[i] != start.east[i] || !peak.west[i] || end.east[i] != start.east[i]) {
            std::cerr << "tap missing, nonnegative or outside the window\n";
            return 1;
        }
        const unsigned shift = 63 - __builtin_clzll(peak.west[i]);
        if (end.west[i] >> shift) {
            std::cerr << "failed retained period\n";
            return 1;
        }
        std::cout << int(shift) - 64 << ' ' << peak.west[i] << ' ' << end.west[i] << '\n';
    }
}
