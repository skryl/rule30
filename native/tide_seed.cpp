// Prepare the left portion of the remote reader. This inverse is only
// used by the encoder. No inverse operation occurs during execution.
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {
constexpr unsigned chunk = 12, mask = (1u << chunk) - 1;
using U = std::uint16_t;
using I = std::int64_t;
constexpr std::uint64_t stripe = 0x3882a6fac39ULL;

// Each low bit is nearer the right edge. The state records the
// previous two reconstructed sites in the right-to-left traversal.
std::array<U, 4 << chunk> table() {
    std::array<U, 4 << chunk> out{};
    for (unsigned word = 0; word < out.size(); ++word) {
        unsigned state = word >> chunk, value = 0;
        for (unsigned j = 0; j < chunk; ++j) {
            unsigned input = ((word >> j) & 1) ^ (state != 0);
            value |= input << j;
            state = (state * 2 + input) & 3;
        }
        out[word] = (state << chunk) | value;
    }
    return out;
}

int bit(I i, I t) {
    return int(stripe >> (((10 * i - t) % 42 + 42) % 42)) & 1;
}
}  // namespace

int main() {
    I n;
    if (!(std::cin >> n) || n < 0 || n > std::numeric_limits<I>::max() / 12000) {
        std::cerr << "Expected a nonnegative reader index\n";
        return 1;
    }
    const I ticks = 42 * n + 24;
    const auto inverse = table();
    std::vector<U> data((23 * ticks + chunk) / chunk, 0);
    data.front() = 1;
    I len = 1;
    for (I age = 0; age < ticks; ++age) {
        // The predecessor extends 24 sites west. To recover its left
        // bit we need the later site one place east of that limit.
        const I first = -1 - 24 * age;
        if (len % chunk) data[len / chunk] &= (1u << (len % chunk)) - 1;
        for (I i = 1; i <= 23; ++i, ++len)
            data[len / chunk] |= bit(first - i, ticks - age) << (len % chunk);
        unsigned carry = 0;
        const I count = (len + chunk - 1) / chunk;
        for (I i = 0; i < count; ++i) {
            unsigned decoded = inverse[carry | data[i]];
            data[i] = decoded & mask;
            carry = decoded & ~mask;
        }
    }
    std::string result(len, '0');
    for (I i = 0; i < len; ++i)
        result[len - 1 - i] += char((data[i / chunk] >> (i % chunk)) & 1);
    std::cout << result << '\n';
}
