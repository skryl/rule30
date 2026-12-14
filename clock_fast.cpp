// Find the permanent first difference between the single-site orbit
// and the same orbit p ticks later, in coordinates moving left.
// The earliest difference never moves left in these coordinates.
// If it stays at one location for p updates, it stays there forever
// (Clock.oscillate). A width cutoff is reported, never extrapolated.
#include "simd.hpp"
#include <algorithm>
#include <iostream>

namespace {
using namespace simd;

struct Answer {
    U position; // equal to width on cutoff
    U tick;
};

template <class V> __attribute__((always_inline)) inline void advance(U *row, U words) {
    // Pack 64 consecutive sites per word, low bit first. The extra
    // word at row[-1] is zero. Reverse order keeps left neighbors intact.
    constexpr U lanes = sizeof(V) / sizeof(U);
    U n = (words + lanes - 1) / lanes * lanes;
    while (n) {
        n -= lanes;
        V current, prev;
        std::memcpy(&current, row + n, sizeof(V));
        std::memcpy(&prev, row + n - 1, sizeof(V));
        V next = ((current << 2) | (prev >> 62)) ^ (current | (current << 1) | (prev >> 63));
        std::memcpy(row + n, &next, sizeof(V));
    }
}

template <class V> __attribute__((always_inline)) inline Answer findTap(U width, U p) {
    const U words = (width + 63) / 64;
    constexpr U lanes = sizeof(V) / sizeof(U);
    // Scratch space at either end allows unaligned vector loads.
    std::vector<U> lhs(words + lanes), rhs(words + lanes);
    U *a = lhs.data() + 1, *b = rhs.data() + 1;
    *a = *b = 1;
    for (U t = 1; t <= p; ++t) advance<V>(b, std::min(words, 1 + 2 * t / 64));
    U seen = width, since = 0, first = 0;
    for (U t = 0;; ++t) {
        U active = std::min(words, 1 + 2 * (p + t) / 64);
        while (first < active && a[first] == b[first]) ++first;
        if (first == active) return {width, t};
        U j = 64 * first + __builtin_ctzll(a[first] ^ b[first]);
        if (j >= width) return {width, t};
        if (j != seen) {
            seen = j;
            since = t;
        }
        if (t - since == p) return {j, since};
        advance<V>(a, std::min(words, 1 + 2 * (t + 1) / 64));
        advance<V>(b, std::min(words, 1 + 2 * (t + p + 1) / 64));
    }
}

Answer scalar(U width, U p) { return findTap<U>(width, p); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) Answer avx2(U width, U p) { return findTap<V256>(width, p); }
__attribute__((target("avx512f,popcnt"))) Answer avx512(U width, U p) { return findTap<V512>(width, p); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

U number(const std::string &s, U limit) {
    size_t n;
    auto value = std::stoull(s, &n);
    if (n != s.size() || value == 0 || value > limit)
        throw std::invalid_argument("number outside search range");
    return value;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4) throw std::invalid_argument("usage: clock_fast max_bits width backend");
    U levels = number(argv[1], 16), width = number(argv[2], 1u << 26);
    std::string name = argv[3];
    auto kernel = select_backend(name, scalar, avx2, avx512);
    std::cout << "{\"backend\":\"" << name << "\",\"width\":" << width << ",\"max_bits\":" << levels
              << ",\"clocks\":[";
    for (U i = 0; i < levels; ++i) {
        U p = U(1) << i;
        auto result = kernel(width, p);
        if (i) std::cout << ',';
        std::cout << "{\"delay\":" << p << ",\"tick\":" << result.tick << ",\"site\":";
        if (result.position == width) {
            std::cout << "null}";
            break;
        }
        std::cout << result.position << '}' << std::flush;
    }
    std::cout << "]}\n";
} catch (const std::exception &e) {
    std::cerr << "clock_fast: " << e.what() << '\n';
    return 1;
}
