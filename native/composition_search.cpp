// Enumerate finite programs where the two stationary detectors fire
// exactly twice. All eight assignments must share the same cutoff.
#include "transfer_word.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using namespace simd;
using clock_word::tick;
constexpr unsigned limit = 1u << 26, end_tick = 340;
using Table = std::array<unsigned, 512>;

inline unsigned matches(const U &x, U y) { return x == y; }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) inline unsigned matches(const V256 &x, U y) {
    return unsigned(_mm256_movemask_pd(_mm256_castsi256_pd((__m256i)(x == y))));
}
__attribute__((target("avx512f"))) inline unsigned matches(const V512 &x, U y) {
    return _mm512_cmpeq_epi64_mask((__m512i)x, _mm512_set1_epi64(y));
}
#endif

template<int words, class V>
__attribute__((always_inline)) inline void pass(V *x, unsigned flip) {
    for (int d = 0; d < 4; ++d) tick<words>(x, 1);
    if (flip) {
        // Replacing the operand touches only site 2, four ticks after detection.
        U mask[sizeof(V) / sizeof(U)];
        for (unsigned j = 0; j < sizeof(V) / sizeof(U); ++j) mask[j] = ((flip >> j) & 1) << 1;
        V edit;
        std::memcpy(&edit, mask, sizeof(V));
        x[0] ^= edit;
    }
    for (int d = 0; d < 3; ++d) tick<words>(x, 1);
    tick<words>(x, 0);
}

template<class V>
__attribute__((always_inline)) inline void evaluate(unsigned p, Table &out) {
    constexpr unsigned width = sizeof(V) / sizeof(U), blocks = 8 / width;
    // A 34-bit seed, including independent data cells at 2 and 8.
    V x[blocks][3]{};
    for (unsigned i = 0; i < blocks; ++i) {
        U seed[width];
        for (unsigned j = 0; j < width; ++j) {
            unsigned k = i * width + j;
            seed[j] = 0x7d | (U(p) << 8) | ((k & 1) << 1) | ((k & 2) << 6);
        }
        std::memcpy(x[i], seed, sizeof(V));
        for (int d = 0; d < 3; ++d) tick<1>(x[i], 1);
        if (matches(x[i][0] & U(1), 1)) return;
        tick<1>(x[i], 0);
        std::memcpy(seed, x[i], sizeof(V));
        for (unsigned j = 0; j < width; ++j) {
            U low = seed[j] & 7, a = (i * width + j) & 1;
            if ((low & 3) != 3 * a || (!a && low)) return;
        }
    }

    unsigned first = 0, second = 0, g = 0, bits = 0, options = 3;
    for (unsigned t = 4; t <= end_tick; t += 8) {
        unsigned zero = 0, one = 0;
        for (unsigned i = 0; i < blocks; ++i) {
            V low = x[i][0] & U(255);
            zero |= matches(low, 0xd3) << (i * width);
            one |= matches(low, 0x3b) << (i * width);
        }
        const unsigned hits = zero | one;
        unsigned flip = 0;
        if (hits) {
            if (hits & second) return;  // A third report before the last lane finishes.
            const unsigned fresh = hits & ~first;
            bits |= one & first;
            second |= hits & first;
            first |= fresh;
            g |= fresh & one;
            flip = (one ^ 0xf0) & fresh;  // k = a + 2b + 4v

            // The second answer must depend only on v and the selected input.
            if ((bits ^ (bits >> 1)) & second & (second >> 1) & 0x55) options &= 2;
            if ((bits ^ (bits >> 2)) & second & (second >> 2) & 0x33) options &= 1;
            if (!options) return;
            if (second == 255) {
                // Prefer the earliest common cutoff, then the smallest program.
                const unsigned code = (((t + 4) / 8) << 26) | p;
                for (unsigned side = 0; side < 2; ++side) {
                    if (!(options & (1u << side))) continue;
                    const unsigned h = side ? (bits & 3) | ((bits >> 2) & 12)
                        : (bits & 1) | ((bits >> 1) & 2) | ((bits >> 2) & 4) | ((bits >> 3) & 8);
                    auto &entry = out[256 * side + 16 * h + (g & 15)];
                    entry = std::min(entry, code);
                }
                return;
            }
        }
        // Keep the intersection of the growing support and the backward
        // cone of the last eight-cell read. It never needs a fourth limb.
        const unsigned width_needed = std::min(34 + t + 8, end_tick - t + 8);
        for (unsigned i = 0; i < blocks; ++i) {
            const unsigned edit = flip >> (i * width);
            if (width_needed <= 64) pass<1>(x[i], edit);
            else if (width_needed <= 128) pass<2>(x[i], edit);
            else pass<3>(x[i], edit);
        }
    }
}

void scalar(unsigned p, Table &t) { evaluate<U>(p, t); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(unsigned p, Table &t) { evaluate<V256>(p, t); }
__attribute__((target("avx512f,popcnt"))) void avx512(unsigned p, Table &t) { evaluate<V512>(p, t); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

unsigned index(const char *s) {
    size_t end;
    auto n = std::stoul(s, &end, 0);
    if (s[end] || n > limit) throw std::invalid_argument("expected index in [0, 67108864]");
    return unsigned(n);
}
}  // namespace

int main(int argc, char **argv) {
    try {
        std::string backend = argc > 1 ? argv[1] : "auto";
        const unsigned stop = argc > 2 ? index(argv[2]) : limit;
        const unsigned start = argc > 3 ? index(argv[3]) : 0;
        if (argc > 4 || start >= stop)
            throw std::invalid_argument("usage: composition_search [auto|avx512|avx2|scalar [stop [start]]]");
        const auto run = select_backend(backend, scalar, avx2, avx512);
        Table programs;
        programs.fill(~0u);
        #pragma omp parallel if (stop - start >= 16384)
        {
            Table local;
            local.fill(~0u);
            #pragma omp for schedule(static)
            for (unsigned p = start; p < stop; ++p) run(p, local);
            #pragma omp critical
            for (int i = 0; i < 512; ++i) programs[i] = std::min(programs[i], local[i]);
        }
        unsigned total = 0;
        for (int k = 0; k < 512; ++k) {
            if (programs[k] == ~0u) continue;
            ++total;
            std::cout << k / 256 << ' ' << k % 16 << ' ' << k / 16 % 16 << ' '
                      << programs[k] << '\n';
        }
        std::cerr << backend << " checked " << stop - start << " programs, found "
                  << total << " of 512 compositions\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
