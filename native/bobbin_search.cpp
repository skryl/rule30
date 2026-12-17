// Look for a live X/Y result on Bobbin's five tag rules. The four lanes
// hold 00, 01, 10, 11. Bit zero of each integer is the next queue head.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#ifdef __AVX2__
#include <immintrin.h>
#endif

using U = std::uint64_t;
using Four = std::array<U, 4>;
constexpr Four left = {2, 2, 4, 4}, right = {2, 4, 2, 4};
constexpr U app[] = {1, 4, 2, 0, 12}, sizeOf[] = {5, 5, 5, 1, 5};

std::string digits(U x, unsigned n) {
    std::string w(n, '0');
    for (unsigned i = 0; i < n; ++i) w[i] += (x >> i) & 1;
    return w;
}

// A candidate must reproduce the complete five-bit alphabet, leave
// exactly the same context, and still be live on all four inputs.
bool result(const Four &x, int length, int ticks, const std::string &layout) {
    U diff = (x[0] ^ x[1]) | (x[0] ^ x[2]) | (x[0] ^ x[3]);
    int i = std::countr_zero(diff) - 1;
    if (i < 0 || i+5 > length || diff != (U{6} << i)) return false;
    unsigned truth = 0;
    for (int k = 0; k < 4; ++k) {
        auto record = (x[k] >> i) & 31;
        if (record != 2 && record != 4) return false;
        if (record == 4) truth |= 1u << k;
    }
    if (truth != 1) return false; // NOR, with input 00 first.
    std::cout << layout << " after " << ticks << " commands at offset " << i;
    for (auto t : x) std::cout << ' ' << digits(t, length);
    std::cout << '\n';
    return true;
}

// Abandon this finite search branch on exhaustion or overflow. Neither
// condition is a negative result about a longer or larger computation.
bool tryWord(const std::string &layout, bool scalar) {
    Four words{}, widths{};
    for (int k = 0; k < 4; ++k) {
        for (char c : layout) {
            U value = c == 'A' ? left[k] : c == 'B' ? right[k] : U(c-'0');
            words[k] |= value << widths[k];
            widths[k] += c == 'A' || c == 'B' ? 5 : 1;
        }
    }
    for (int s = 0; s < 150; ++s) {
        const int r = s%5;
#ifdef __AVX2__
        if (!scalar) {
            auto data = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(words.data()));
            auto n = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(widths.data()));
            auto one = _mm256_set1_epi64x(1);
            auto enable = _mm256_sub_epi64(_mm256_setzero_si256(), data & one);
            n = _mm256_sub_epi64(n, one);
            data = _mm256_srli_epi64(data, 1) |
                _mm256_sllv_epi64(_mm256_set1_epi64x(app[r]) & enable, n);
            n = _mm256_add_epi64(n, _mm256_set1_epi64x(sizeOf[r]) & enable);
            _mm256_storeu_si256(reinterpret_cast<__m256i *>(words.data()), data);
            _mm256_storeu_si256(reinterpret_cast<__m256i *>(widths.data()), n);
        } else
#else
        (void)scalar;
#endif
        {
            for (int k = 0; k < 4; ++k) {
                bool high = words[k] & 1;
                words[k] >>= 1;
                --widths[k];
                if (high) {
                    words[k] |= app[r] << widths[k];
                    widths[k] += sizeOf[r];
                }
            }
        }
        for (auto n : widths) if (n == 0 || n > 59) return false;
        if (r == 4 && widths[0] == widths[1] && widths[0] == widths[2] &&
            widths[0] == widths[3] && result(words, widths[0], s+1, layout)) return true;
    }
    return false;
}

int main(int argc, char **argv) {
    const bool scalar = argc == 2 && std::string_view(argv[1]) == "--scalar";
    if (argc > 1 && !scalar) {
        std::cerr << "usage: bobbin_search [--scalar]\n";
        return 2;
    }
#ifdef __AVX2__
    std::cerr << (scalar ? "scalar" : "avx2") << '\n';
#else
    std::cerr << "scalar\n";
#endif
    for (int n = 0; n <= 10; ++n)
        for (int i = 0; i <= n; ++i)
            for (int j = i; j <= n; ++j)
                for (int bits = 0; bits < (1 << n); ++bits) {
                    auto layout = digits(bits, n);
                    layout.insert(j, "B");
                    layout.insert(i, "A");
                    if (tryWord(layout, scalar)) return 0;
                }
    return 1;
}
