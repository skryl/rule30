// Direct evolution of two 64-cell moving suffixes by ordinary Rule 30.
// Bit zero is the moving left edge. Every bit strictly above bit 63 is blank.
// Build with c++ -O3 -std=c++17 -march=native native/copper_guard_march.cpp -o /tmp/march
#include <cstdint>
#include <iostream>
#if defined(__SSE2__)
#include <emmintrin.h>
#endif

int main() {
    std::uint64_t a, b, ticks;
    while (std::cin >> a >> b >> ticks) {
#if defined(__SSE2__)
        const std::uint64_t input[] = {a, b};
        auto v = _mm_loadu_si128(reinterpret_cast<const __m128i *>(input));
        for (std::uint64_t t = 0; t < ticks; ++t)
            v = _mm_xor_si128(v, _mm_or_si128(_mm_srli_epi64(v, 1), _mm_srli_epi64(v, 2)));
        std::uint64_t output[2];
        _mm_storeu_si128(reinterpret_cast<__m128i *>(output), v);
        a = output[0];
        b = output[1];
#else
        for (std::uint64_t t = 0; t < ticks; ++t) {
            a ^= (a >> 1) | (a >> 2);
            b ^= (b >> 1) | (b >> 2);
        }
#endif
        std::cout << a << " " << b << "\n";
    }
    return std::cin.eof() ? 0 : 1;
}
