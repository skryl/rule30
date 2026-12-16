// Four independent 128-bit moving half-lines, with zero above the window.
// Print the initial words and each successive strobe. No period reduction
// is used in this runner. Each shift is a literal one-tick Rule 30 update.
#include <cstdint>
#include <iostream>
#if defined(__AVX512VBMI2__) && defined(__AVX512BW__)
#include <immintrin.h>
#endif

using U = std::uint64_t;

int main() {
    U ticks;
    unsigned steps;
    U words[8];
    if (!(std::cin >> ticks >> steps) || !ticks || steps > 4096) return 2;
    for (auto &w : words)
        if (!(std::cin >> w)) return 2;
    for (unsigned i = 0;; ++i) {
        for (unsigned j = 0; j < 8; ++j)
            std::cout << words[j] << (j == 7 ? '\n' : ' ');
        if (i == steps) break;
#if defined(__AVX512VBMI2__) && defined(__AVX512BW__)
        auto x = _mm512_loadu_si512(words);
        for (U t = 0; t < ticks; ++t) {
            const auto hi = _mm512_bsrli_epi128(x, 8);
            const auto a = _mm512_shrdi_epi64(x, hi, 1);
            const auto b = _mm512_shrdi_epi64(x, hi, 2);
            x = _mm512_xor_si512(x, _mm512_or_si512(a, b));
        }
        _mm512_storeu_si512(words, x);
#else
        for (unsigned j = 0; j < 8; j += 2) {
            auto x = (static_cast<unsigned __int128>(words[j+1]) << 64) | words[j];
            for (U t = 0; t < ticks; ++t) x ^= (x >> 1) | (x >> 2);
            words[j] = static_cast<U>(x);
            words[j+1] = static_cast<U>(x >> 64);
        }
#endif
    }
}
