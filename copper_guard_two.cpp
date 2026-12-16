// One uninterrupted retained-strip period for the two-rule Queue.
// The east exterior is blank. A clipped right-moving strip is closed
// under x ^= (x >> 1) | (x >> 2). No sender or inversion is simulated.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr unsigned P = 16384;

static Wide tick(Wide x) {
    return x ^ ((x >> 1) | (x >> 2));
}

static unsigned top(Wide x) {
    if (!x) throw std::runtime_error("increase strip width");
    const auto hi = U(x >> 64);
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(U(x));
}

int main(int argc, char **argv) {
    if (argc != 2 || (std::string(argv[1]) != "1" && std::string(argv[1]) != "2")) {
        std::cerr << "usage: copper_guard_two 1|2\n";
        return 2;
    }
    const unsigned k = 6*(argv[1][0]-'0') + 7;
    const unsigned length = 2u << k;
    const std::string header = "111011010011";
    const unsigned origin = 128-header.size();
    Wide x = 0;
    for (unsigned i = 0; i < header.size(); ++i)
        x |= Wide(header[i]-'0') << (origin+i);
    x = tick(x);
    std::vector<Wide> windows(length);
    for (auto& row : windows) {
        row = x;
        for (unsigned i = 0; i < P; ++i) x = tick(x);
    }
    const unsigned tap = top(windows[0] ^ windows[length/2]);
    if (tap >= origin || ((windows[0] ^ x) >> tap))
        throw std::runtime_error("failed to return");
    for (unsigned i = 0; i < length/2; ++i) {
        if (((windows[i] ^ windows[i+length/2]) >> tap) != 1)
            throw std::runtime_error("expected exactly one changed bit above cut");
    }
    std::string bits;
    bits.reserve(length);
    for (auto row : windows) bits += char('0' + ((row >> tap) & 1));
    std::cout << origin-tap << '\n' << bits << '\n';
}
