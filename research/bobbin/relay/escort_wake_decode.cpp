// Invert two stationary columns. No terminal row or initial data enter this program.
// The low bit of each packed word records the earliest observation.
#include "simd.hpp"
#include <algorithm>
#include <iostream>

namespace {
using namespace simd;

template<class V>
__attribute__((always_inline)) inline void peel(U* a, U* b, std::string& out) {
    constexpr std::size_t step = sizeof(V) / sizeof(U);
    for (std::size_t s = 0; s < out.size(); ++s) {
        out[s] = char('0' + (a[0] & 1));
        // The next pass uses exactly one fewer tick. High padding bits
        // cannot influence the valid prefix, even when the width shrinks.
        const auto remaining = out.size() - s - 1;
        for (std::size_t j = 0; j * 64 < remaining; j += step) {
            V center, east, overlap;
            std::memcpy(&center, a + j, sizeof(V));
            std::memcpy(&east, b + j, sizeof(V));
            std::memcpy(&overlap, a + j + 1, sizeof(V));
            V west = ((center >> 1) | (overlap << 63)) ^ (center | east);
            std::memcpy(b + j, &west, sizeof(V));
        }
        std::swap(a, b);
    }
}

void one(U* a, U* b, std::string& out) { peel<U>(a, b, out); }
#ifdef X86_DISPATCH
__attribute__((target("avx2")))
void four(U* a, U* b, std::string& out) { peel<V256>(a, b, out); }
__attribute__((target("avx512f")))
void eight(U* a, U* b, std::string& out) { peel<V512>(a, b, out); }
#else
constexpr auto four = one, eight = one;
#endif
}

int main(int argc, char** argv) try {
    std::string backend = argc > 1 ? argv[1] : "auto";
    auto run = simd::select_backend(backend, one, four, eight);
    std::string a, b;
    if (!(std::cin >> a >> b) || a.size() != b.size() ||
        a.find_first_not_of("01") != std::string::npos ||
        b.find_first_not_of("01") != std::string::npos)
        throw std::invalid_argument("expected two binary columns of equal positive length");
    std::vector<U> x(a.size()/64+9), y(x.size());
    for (std::size_t t = 0; t < a.size(); ++t) {
        x[t/64] |= U(a[t]-'0') << (t%64);
        y[t/64] |= U(b[t]-'0') << (t%64);
    }
    std::string out(a.size(), '0');
    run(x.data(), y.data(), out);
    std::cout << backend << '\n' << out << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
