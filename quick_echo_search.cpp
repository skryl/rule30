// Search all 23-bit programs with fixed data at physical sites 7 and 14.
// Each candidate is evaluated on all (a, b, latch) assignments.
#include "transfer_word.hpp"
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr unsigned limit = 1u << 23;
constexpr int rounds = 55;

// The right state starts in 25 cells. Only eight low cells are observed,
// so max_t min(25+t, 8+437-t) <= 235 cells matter at any one tick.
constexpr int limbs = 4;

struct Choice {
    unsigned program = 0;
    int last = 0;
};
using Results = std::array<Choice, 512>;

template<class V>
__attribute__((always_inline)) inline void trial(unsigned program, Results &out) {
    constexpr int width = sizeof(V) / sizeof(U);
    int first[8]{}, second[8]{}, last = 0;
    for (int base = 0; base < 8; base += width) {
        U words[width], change[width];
        int hits[width]{}, finished = 0;
        for (int j = 0; j < width; ++j) {
            const int k = base+j;
            words[j] = program | ((k & 1) << 6) | ((k & 2) << 12);
        }
        V x[limbs]{};
        std::memcpy(x, words, sizeof(V));
        for (int d = 0; d < 3; ++d) clock_word::tick<limbs>(x, 1);
        std::memcpy(words, x, sizeof(V));
        for (U w : words) if (w & 1) return;
        clock_word::tick<limbs>(x, 0);
        std::memcpy(words, x, sizeof(V));
        for (U w : words) if ((w & 7) && (w & 3) != 3) return;
        for (int i = 0; i < rounds; ++i) {
            clock_word::tick<limbs>(x, 1);
            std::memcpy(words, x, sizeof(V));
            for (int j = 0; j < width; ++j) {
                change[j] = 0;
                const int w = int(words[j] & 255), k = base+j;
                if (hits[j] == 2 || (w != 120 && w != 28)) continue;
                if (++hits[j] == 1) {
                    first[k] = (w == 120);
                    change[j] = U(first[k] ^ (k >> 2)) << 1;
                } else {
                    second[k] = (w == 120);
                    ++finished;
                    if (5 + 8*i > last) last = 5 + 8*i;
                }
            }
            if (finished == width) break;
            if (i+1 == rounds) return;
            for (int d = 0; d < 3; ++d) clock_word::tick<limbs>(x, 1);
            V m;
            std::memcpy(&m, change, sizeof(V));
            x[0] ^= m;
            for (int d = 0; d < 3; ++d) clock_word::tick<limbs>(x, 1);
            clock_word::tick<limbs>(x, 0);
        }
    }
    int g = 0;
    for (int k = 0; k < 4; ++k) g |= first[k] << k;
    for (int s = 0; s < 2; ++s) {
        int h = 0;
        bool agrees = true;
        for (int k = 0; k < 8; ++k) {
            if (second[k] != second[k ^ (2 >> s)]) agrees = false;
            h |= second[k] << (((k >> s) & 1) + 2*(k >> 2));
        }
        Choice &old = out[256*s + 16*h + g];
        if (agrees && (!old.last || last < old.last)) old = {program, last};
    }
}

void scalar(unsigned p, Results &r) { trial<U>(p, r); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(unsigned p, Results &r) { trial<V256>(p, r); }
__attribute__((target("avx512f,popcnt"))) void avx512(unsigned p, Results &r) { trial<V512>(p, r); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
} // namespace

int main(int argc, char **argv) {
    std::string mode = argc > 1 ? argv[1] : "auto";
    auto run = simd::select_backend(mode, scalar, avx2, avx512);
    Results out{};
    for (unsigned i = 0; i < limit; ++i) {
        unsigned program = (i & 63) | ((i & 4032) << 1) | ((i >> 12) << 14);
        run(program, out);
    }
    for (const auto &z : out) {
        if (!z.last) return 1;
        std::cout << z.program << '\n';
    }
}
