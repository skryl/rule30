// The population tests take just a duration and seventeen clock pairs.
// Restart mode also takes a later row and inverts it under a known clock.
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {
using Unit = std::uint16_t;
constexpr unsigned width = 12, mask = (1u << width) - 1;

// This is the same twelve-site inverse used for tide_seed. The low input
// bit is the site closest to the two predecessor bits carried in state.
std::array<Unit, 4 << width> inverse() {
    std::array<Unit, 4 << width> table{};
    for (unsigned w = 0; w < table.size(); ++w) {
        unsigned state = w >> width, value = 0;
        for (unsigned i = 0; i < width; ++i) {
            unsigned b = ((w >> i) & 1) ^ (state != 0);
            value |= b << i;
            state = (state * 2 + b) & 3;
        }
        table[w] = (state << width) | value;
    }
    return table;
}
}  // namespace

int main(int argc, char **argv) {
    using Index = std::int64_t;
    const bool difference = argc == 2 && std::string(argv[1]) == "--difference";
    const bool load = argc == 2 && std::string(argv[1]) == "--load";
    if (argc > 1 && !difference && !load) {
        std::cerr << "usage: hidden_tile_pin [--difference | --load]\n";
        return 1;
    }
    Index ticks;
    std::string clock, target = difference ? "10000010" : "01111111";
    if (!(std::cin >> ticks >> clock) || ticks < 0 ||
        (clock.size() != 17 && !(load && clock.size() == 2)) ||
        clock.find_first_not_of("0123") != std::string::npos ||
        (load && !(std::cin >> target)) || target.find_first_not_of("01") != std::string::npos ||
        target.size() > std::size_t(std::numeric_limits<Index>::max() - 32) ||
        ticks > (std::numeric_limits<Index>::max() - 32 - Index(target.size())) / 3) {
        std::cerr << "Expected a duration, clock in base four and binary target in load mode\n";
        return 1;
    }
    const auto table = inverse();
    const Index count = Index(target.size());
    const auto n = 3 * ticks + count;
    // In --load mode the westernmost target site is even, with the first
    // stripe bit (at the site immediately west of that) equal to zero.
    const Index phase = load ? 1 - count % 2 : difference;
    std::vector<Unit> cells((n + width - 1) / width, 0);
    for (Index i = 0; i < count; ++i)
        cells[i / width] |= unsigned(target[count - 1 - i] - '0') << (i % width);
    for (Index u = 0; u < ticks; ++u) {
        // Restart.tail bounds the additional width by three sites per age.
        const Index live = count + 3 * u;
        const Index len = (live + 3 + width - 1) / width;
        for (Index i = live; i < live + 3; ++i) {
            cells[i / width] &= ~(1u << (i % width));
            cells[i / width] |= unsigned(((u ^ i) % 2) == phase) << (i % width);
        }
        unsigned carry = unsigned(clock[(ticks - 1 - u) % clock.size()] - '0') << width;
        for (Index j = 0; j < len; ++j) {
            unsigned z = table[carry | cells[j]];
            cells[j] = z & mask;
            carry = z & ~mask;
        }
    }
    std::string out(n, '0');
    for (Index i = 0; i < n; ++i)
        out[n - 1 - i] += char((cells[i / width] >> (i % width)) & 1);
    std::cout << out << '\n';
}
