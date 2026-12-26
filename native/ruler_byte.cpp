// Find periodic control strips for the two gates (v,w,z) = 5,6.
// The state stores 128 ticks per ray. Simultaneous temporal rotations
// of all rays have the same descendants, up to another rotation.
#include "simd.hpp"
#include <array>
#include <iostream>

using Column = unsigned __int128;
using Extract = unsigned(*)(Column);

static unsigned scalar(Column a) {
    unsigned code = 0;
    for (unsigned i = 0; i < 8; ++i)
        code |= unsigned((a >> (16*i)) & 1) << i;
    return code;
}

#ifdef X86_DISPATCH
__attribute__((target("avx2"))) static unsigned avx2(Column a) {
    __m128i x;
    std::memcpy(&x, &a, sizeof(x));
    auto heads = _mm256_slli_epi32(_mm256_cvtepu16_epi32(x), 31);
    return _mm256_movemask_ps(_mm256_castsi256_ps(heads));
}

__attribute__((target("avx512f"))) static unsigned avx512(Column a) {
    __m128i x;
    std::memcpy(&x, &a, sizeof(x));
    auto heads = _mm512_maskz_cvtepu16_epi64(255, x);
    return _mm512_test_epi64_mask(heads, _mm512_set1_epi64(1));
}
#else
constexpr Extract avx2 = scalar, avx512 = scalar;
#endif

static Column rotate(Column a, int n) { return (a >> n) | (a << (128-n)); }

struct Search {
    static constexpr int width = 437;
    Extract extract;
    std::array<Column, width> path{};
    std::array<bool, 256> found{};
    unsigned count = 0;

    // The gate sends (f,g) to (f xor v, g xor (w and f) xor z).
    // A column bit t represents the start time, modulo 128.
    void record(Column a, Column b, int n, int period) {
        Column v = a | b, w = ~a, z = a;
        for (int span = 1; span < 16; span *= 2) {
            z ^= rotate(z, span) ^ (rotate(w, span) & v);
            w ^= rotate(w, span);
            v ^= rotate(v, span);
        }
        // Gate 5 has w=0 and gate 6 has w=1. Both have v=!w and z=1.
        Column ok = z & (v ^ w);
        for (int span : {64, 32, 16}) ok &= ok >> span;
        unsigned mask = unsigned(ok) & 65535;
        while (mask) {
            int start = __builtin_ctz(mask);
            mask &= mask-1;
            unsigned code = extract(w >> start);
            for (int k = 0; k < period; k += 16) {
                if (!found[code]) {
                    found[code] = true;
                    ++count;
                    std::cout << code << ' ';
                    int tick = (start+k) % period;
                    for (int i = 0; i < n; ++i)
                        std::cout << unsigned((path[i] >> tick) & 1);
                    std::cout << '\n';
                }
                code = (code >> 1) | ((code & 1) << 7);
            }
        }
    }

    void extend(Column a, Column b, int n, int period) {
        if (count == 256) return;
        record(a, b, n, period);
        if (n == width) return;
        Column c = a | b;
        for (int i = 1; i < 128; i *= 2) c ^= c << i;
        if (c >> 127) return; // Odd number of toggles. No 128-tick return.
        c <<= 1;
        path[n] = c;
        if (period < 128 && ((c >> period) & 1)) {
            // Rotating by period interchanges the two descendants
            // and leaves every ray already in the path unchanged.
            extend(c, a, n+1, 2*period);
        } else {
            extend(c, a, n+1, period);
            path[n] = ~c;
            extend(~c, a, n+1, period);
        }
    }
};

int main(int argc, char **argv) {
    if (argc > 2) return 2;
    std::string backend = argc == 2 ? argv[1] : "auto";
    try {
        Search s{simd::select_backend<Extract>(backend, scalar, avx2, avx512)};
        s.path[0] = ~Column(0);
        s.extend(s.path[0], 0, 1, 1);
        std::cerr << backend << " " << s.count << " programs\n";
        return s.count == 256 ? 0 : 1;
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 2;
    }
}
