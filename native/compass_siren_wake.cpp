// Exact evolution of a right-moving 128-site suffix with a zero east tail.
// Input gives its high and low halves, the strobe spacing and how many
// strobes to run. No Queue or Siren arithmetic enters this program.
// Build with c++ -O3 -std=c++17 native/compass_siren_wake.cpp -o /tmp/siren-wake
#include <cstdint>
#include <iostream>

int main() {
    std::ios::sync_with_stdio(false);
    using Wide = unsigned __int128;
    std::uint64_t high, low, period, count;
    if (!(std::cin >> high >> low >> period >> count) || !period)
        return 1;
    Wide x = (Wide(high) << 64) | low;
    for (std::uint64_t s = 0; s < count; ++s) {
        for (std::uint64_t t = 0; t < period; ++t)
            x ^= (x >> 1) | (x >> 2);
        std::cout << std::uint64_t(x >> 64) << ' ' << std::uint64_t(x) << '\n';
    }
    return 0;
}
