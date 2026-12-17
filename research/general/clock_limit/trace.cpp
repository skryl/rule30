// Evolve the exact past cone of the fixed 17-site detector through the
// requested last tick. Bit 0 initially occupies site -ticks. At tick t,
// bit i occupies site i+t-ticks. Higher cells are initially all zero.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    std::size_t ticks, size;
    if (!(std::cin >> ticks >> size) || !size) return 1;
    std::vector<std::uint64_t> words(size + 2);
    for (std::size_t i = 0; i < size; ++i)
        if (!(std::cin >> words[i])) return 1;

    std::size_t at, bit;
    if (!(std::cin >> at >> bit)) return 3;

    constexpr std::uint64_t mask = (1u << 17) - 1;
    constexpr std::uint64_t marker = 0x722eabc6 & mask;
    for (std::size_t t = 0; t <= ticks; ++t) {
        const auto d = ticks-t;
        const auto index = d/64;
        const auto offset = d%64;
        if (index >= size) return 2;
        if (t == at) {
            if (bit/64 >= size) return 4;
            auto& x = words[bit / 64];
            const auto high = std::uint64_t{1} << (bit%64);
            if (!(x & high)) return 5;
            x ^= high;
        }
        auto seen = words[index] >> offset;
        if (offset > 47) seen |= words[index+1] << (64-offset);
        if ((seen & mask) == marker) std::cout << t << '\n';
        // Only indices through 2*d+16 can still reach any observation.
        auto end = std::min(size, (2*d+16)/64 + 1);
        auto* row = words.data();
        for (std::size_t i = 0; i < end; ++i) {
            const auto a = row[i];
            const auto b = row[i+1];
            row[i] = a ^ ((a >> 1) | (a >> 2) | (b << 63) | (b << 62));
        }
    }
}
