// Continue a known period-32 trace to its first zero successor.
// Input is the 32-bit time trace on ray 87867. Its predecessor
// is zero. Each nonzero trace forces the entire next trace.
// At a zero this program stops without choosing a free phase.
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

using U = std::uint32_t;

// Solve c(t+1) = a(t) XOR (b(t) OR c(t)) on a 32-cycle.
// Write this as d(t+1) XOR (keep(t+1) AND c(t)). After five
// doublings the dependence on c vanishes since b is nonzero.
U following(U a, U b) {
    U d = std::rotl(a ^ b, 1);
    U keep = ~std::rotl(b, 1);
    for (int s = 1; s < 32; s *= 2) {
        d ^= keep & std::rotl(d, s);
        keep &= std::rotl(keep, s);
    }
    return d;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Supply the measured delay-16 trace as a decimal integer.\n";
        return 1;
    }
    auto trace = std::stoull(argv[1]);
    if (!trace || trace > UINT32_MAX) return 1;
    U a = 0, b = U(trace);
    std::uint64_t j = 87867;
    while (b) {
        U c = following(a, b);
        if (std::rotr(c, 1) != (a ^ (b | c))) return 2;
        a = b;
        b = c;
        ++j;
    }
    std::cout << "zero predecessor_trace weight\n"
              << j << ' ' << a << ' ' << std::popcount(a) << '\n';
}
