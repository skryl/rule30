// Exact Rule 30 light-cone samples. Bit j after t ticks denotes site j+t.
// The live interval shrinks on the right by two sites per tick. In this
// frame a suffix of all zeroes stays zero, so we can skip those words.
#include "simd.hpp"
#include <algorithm>
#include <charconv>
#include <iostream>

namespace {
using namespace simd;
using Row = std::vector<U>;

U natural(const char *s) {
    U n;
    auto stop = s + std::strlen(s);
    auto parsed = std::from_chars(s, stop, n);
    if (parsed.ec != std::errc{} || parsed.ptr != stop)
        throw std::invalid_argument("expected a nonnegative integer");
    return n;
}

template<class V>
__attribute__((always_inline)) inline void advance(U *x, U words, U width, U ticks) {
    constexpr U lanes = sizeof(V) / sizeof(U);
    for (U t = 0; t < ticks; ++t) {
        width -= 2;
        U end = std::min(words, (width+63)/64);
        for (U i = 0; i < end; i += lanes) {
            V now, right;
            std::memcpy(&now, x+i, sizeof(V));
            std::memcpy(&right, x+i+1, sizeof(V));
            V next = now ^ ((now >> 1) | (right << 63) | (now >> 2) | (right << 62));
            std::memcpy(x+i, &next, sizeof(V));
        }
    }
}

void scalar(U *x, U w, U n, U t) { advance<U>(x,w,n,t); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(U *x, U w, U n, U t) {
    advance<V256>(x,w,n,t);
}
__attribute__((target("avx512f"))) void avx512(U *x, U w, U n, U t) {
    advance<V512>(x,w,n,t);
}
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
} // namespace

int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool change = argc == 5 && std::string(argv[2]) == "--flip";
    if (argc != 2 && !change)
        throw std::invalid_argument("usage: orbit_fast backend [--flip tick ray]");
    std::string backend = argv[1];
    auto update = select_backend(backend, scalar, avx2, avx512);
    std::string bits;
    if (!(std::cin >> bits) || bits.find_first_not_of("01") != std::string::npos)
        throw std::invalid_argument("expected binary initial cone");
    U width = bits.size(), last = 0, time = 0;
    U tick = change ? natural(argv[3]) : 0;
    U ray = change ? natural(argv[4]) : 0;
    if (change && (tick > width/2 || ray >= width-2*tick))
        throw std::invalid_argument("flip outside the cone");
    Row row((width+63)/64+8);
    for (U i = 0; i < width; ++i) {
        if (bits[i] == '1') {
            row[i/64] |= U(1) << (i%64);
            last = i/64+1;
        }
    }
    std::cout << backend << '\n';
    U t, pos, len;
    while (std::cin >> std::ws && !std::cin.eof()) {
        if (!(std::cin >> t >> pos >> len) || t < time || t > width/2 ||
            pos > width-2*t || len > width-2*t-pos)
            throw std::invalid_argument("invalid sample or insufficient cone");
        // All samples at the chosen tick precede the intervention. A flip
        // can activate a new word far beyond the old nonzero suffix.
        if (change && tick < t) {
            update(row.data(), last, width-2*time, tick-time);
            time = tick;
            row[ray/64] ^= U(1) << (ray%64);
            last = std::max(last, ray/64+1);
            change = false;
        }
        update(row.data(), last, width-2*time, t-time);
        time = t;
        for (U j = pos; j < pos+len; ++j)
            std::cout.put(char('0'+((row[j/64] >> (j%64)) & 1)));
        std::cout.put('\n');
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
