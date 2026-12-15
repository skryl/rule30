// Prepare the timing stripe for the two population tests. Only a length,
// a mode and seventeen clock pairs enter the inverse. No data packet is read.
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
    const bool difference = argc == 2 && std::string(argv[1]) == "--difference";
    if (argc > 1 && !difference) {
        std::cerr << "usage: hidden_tile_pin [--difference]\n";
        return 1;
    }
    std::int64_t ticks;
    std::string clock;
    if (!(std::cin >> ticks >> clock) || ticks < 0 ||
        ticks > (std::numeric_limits<std::int64_t>::max() - 32) / 3 ||
        clock.size() != 17 || clock.find_first_not_of("0123") != std::string::npos) {
        std::cerr << "Expected a nonnegative time and 17 base-four digits\n";
        return 1;
    }
    const auto table = inverse();
    const auto n = 3 * ticks + 8;
    std::vector<Unit> cells((n + width - 1) / width, difference ? 0xaaa : 0x555);
    cells[0] = difference ? 0xa82 : 0x57f;
    for (std::int64_t u = 0; u < ticks; ++u) {
        // See Station.tail and Difference.tail. Rays i >= 6+3*(u+1) are
        // alternating, so the additional chunk (if any) is known.
        const auto len = (9 + 3 * u + width - 1) / width;
        if (u && len > (6 + 3 * u + width - 1) / width)
            cells[len - 1] = ((u & 1) != difference) ? 0xaaa : 0x555;
        unsigned carry = unsigned(clock[(ticks - 1 - u) % 17] - '0') << width;
        for (std::int64_t j = 0; j < len; ++j) {
            unsigned z = table[carry | cells[j]];
            cells[j] = z & mask;
            carry = z & ~mask;
        }
    }
    std::string out(n, '0');
    for (std::int64_t i = 0; i < n; ++i) {
        unsigned bit = i >= 6 + 3 * ticks ? ((ticks ^ i) % 2 == difference)
                                          : (cells[i / width] >> (i % width)) & 1;
        out[n - 1 - i] += char(bit);
    }
    std::cout << out << '\n';
}
