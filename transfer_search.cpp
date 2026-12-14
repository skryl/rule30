// Find 23-bit programs for pairs of gates on the eight-tick controller.
// Each lane holds one (a,b,v) assignment, where v replaces the captured b.
// Ordinary, unedited data are the four lanes with v == b.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>

namespace {
using namespace simd;
constexpr unsigned limit = 1u << 23;
using Table = std::array<unsigned, 256>;

// First data cell is bit zero. Four initial ticks complete a half pass.
// Six words suffice: the initial 48-bit word grows by at most 316 bits.
template<class V>
__attribute__((always_inline)) inline void tick(V (&x)[6], U clock) {
    V left = V{} + clock;
    for (int i = 0; i < 6; ++i) {
        const V right = i == 5 ? V{} : x[i + 1] << 63;
        const V old = x[i];
        x[i] = ((old << 1) | left) ^ (old | (old >> 1) | right);
        left = old >> 63;
    }
}

template<class V>
__attribute__((always_inline)) inline int evaluate(unsigned program) {
    constexpr int width = sizeof(V) / sizeof(U);
    unsigned g = 0, h = 0;
    for (int first = 0; first < 8; first += width) {
        U words[width], change[width];
        int count[width]{}, finished = 0;
        for (int j = 0; j < width; ++j) {
            const int k = first + j;
            words[j] = (U(program) << 25) | 0x97d | ((k & 1) << 1) | ((k & 2) << 6);
        }
        V x[6]{};
        std::memcpy(x, words, sizeof(V));
        for (int d = 0; d < 3; ++d) tick(x, 1);
        std::memcpy(words, x, sizeof(V));
        for (U w : words) if (w & 1) return -1;  // clock safety at phase seven
        tick(x, 0);

        for (int t = 4; t <= 316; t += 8) {
            std::memcpy(words, x, sizeof(V));
            for (int j = 0; j < width; ++j) {
                change[j] = 0;
                if (count[j] == 13) continue;
                const int k = first + j, a = k & 1, b = (k >> 1) & 1, v = k >> 2;
                const int low = int(words[j] & 31);
                if (t == 4 && ((low & 3) != 3 * a || (!a && (low & 4)))) return -1;
                if ((low & 7) != 3 || !(low & 24)) continue;
                const int data = (low >> 3) & 1;
                switch (++count[j]) {
                    case 1:
                        if (t != (a && !b ? 12 : 20) || data != b) return -1;
                        change[j] = U(b ^ v) << 1;
                        break;
                    case 2:
                        if (data != !(a && v)) return -1;
                        break;
                    case 12: g |= data << k; break;
                    case 13: h |= data << k; ++finished; break;
                    default: break;
                }
            }
            if (finished == width) break;
            if (t == 316) return -1;
            for (int d = 0; d < 4; ++d) tick(x, 1);
            if (t == 12 || t == 20) {
                V mask;
                std::memcpy(&mask, change, sizeof(V));
                x[0] ^= mask;
            }
            for (int d = 0; d < 3; ++d) tick(x, 1);
            tick(x, 0);
        }
    }
    // The old b must not affect either truth table once v is supplied.
    if (((g ^ (g >> 2)) | (h ^ (h >> 2))) & 0x33) return -1;
    return int((g & 3) | ((g >> 2) & 12) | ((h & 3) << 4) | ((h & 48) << 2));
}

int scalar(unsigned p) { return evaluate<U>(p); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) int avx2(unsigned p) { return evaluate<V256>(p); }
__attribute__((target("avx512f,popcnt"))) int avx512(unsigned p) { return evaluate<V512>(p); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

unsigned index(const char *s) {
    size_t end;
    auto n = std::stoul(s, &end, 0);
    if (s[end] || n > limit) throw std::invalid_argument("expected index in [0, 8388608]");
    return unsigned(n);
}
}  // namespace

int main(int argc, char **argv) {
    try {
        std::string backend = argc > 1 ? argv[1] : "auto";
        const unsigned stop = argc > 2 ? index(argv[2]) : limit;
        const unsigned start = argc > 3 ? index(argv[3]) : 0;
        if (argc > 4 || start >= stop)
            throw std::invalid_argument("usage: transfer_search [auto|avx512|avx2|scalar [stop [start]]]");
        const auto run = select_backend(backend, scalar, avx2, avx512);
        Table programs;
        programs.fill(limit);
        #pragma omp parallel if (stop - start >= 8192)
        {
            Table local;
            local.fill(limit);
            #pragma omp for schedule(static)
            for (unsigned p = start; p < stop; ++p) {
                const int result = run(p);
                if (result >= 0 && local[result] == limit) local[result] = p;
            }
            #pragma omp critical
            for (int i = 0; i < 256; ++i) programs[i] = std::min(programs[i], local[i]);
        }
        unsigned total = 0;
        for (int k = 0; k < 256; ++k) {
            if (programs[k] == limit) continue;
            ++total;
            std::cout << k % 16 << ' ' << k / 16 << ' ' << programs[k] << '\n';
        }
        std::cerr << backend << " checked " << stop - start << " programs, found "
                  << total << " of 256 pairs\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
