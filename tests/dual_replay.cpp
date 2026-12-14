// Cross-check all dual packets. Build with g++ -O3 -std=c++17.
// Pipe "python3 dual.py --cases" into this program, with --direct
// for an additional 2^33 literal forward ticks on one closed prefix.
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>

using Word = __uint128_t;
constexpr Word mask(unsigned width) { return (Word(1) << width) - 1; }
constexpr unsigned width = 110;

// Ray i at tick t is site t-i. High discarded rays cannot influence
// any lower ray. Unsigned wrap at 128 bits is therefore harmless.
static inline Word tick(Word x) {
    return x ^ ((x << 1) | (x << 2));
}

// Solve the forward equation from right to left. This implementation
// does not use the carry-state table or any inverse scan library.
Word predecessor(Word y) {
    Word x = 0;
    for (unsigned i = 0; i < width; ++i)
        x |= (y ^ tick(x)) & (Word(1) << i);
    return x;
}

unsigned pair(Word x, unsigned start) {
    return ((x >> (start + 12)) & 1) | (((x >> (start + 32)) & 1) << 1);
}

bool replay(Word input, unsigned f, unsigned s, bool direct) {
    if (input > mask(width) || pair(input, 0) != s) return false;
    std::array<Word, 7> x;
    x[0] = input;
    for (int i = 0; i < 6; ++i) {
        x[i + 1] = predecessor(x[i]);
        if ((tick(x[i + 1]) & mask(width)) != x[i]) return false;
    }
    const unsigned result = (f >> (2*s)) & 3;
    const std::array<unsigned, 4> writes = {0, 1, 3 - (result >> 1), result};
    for (int i = 0; i < 4; ++i)
        if (pair(x[i+3], 70) != writes[i]) return false;
    if (direct && f == 0x3a && s == 0) {
        // This seed has a much shorter prefix period than the uniform
        // power-of-two bound. Verify the return and every sampled state.
        constexpr Word used = mask(103);
        constexpr uint64_t period = uint64_t(1) << 33;
        Word y = input;
        for (uint64_t i = 0; i < period - 6; ++i) y = tick(y);
        for (int r = 6; r >= 0; --r) {
            if ((y & used) != (x[r] & used)) return false;
            if (r > 0) y = tick(y);
        }
        std::cout << "Direct replay: opcode 3A, input 00, output 01. "
                  << period << " ticks, rays 0 through 102.\n";
    }
    return true;
}

int main(int argc, char** argv) {
    const bool direct = argc == 2 && std::string_view(argv[1]) == "--direct";
    if (argc != 1 && !direct) {
        std::cerr << "usage: dual_replay [--direct] < cases\n";
        return 2;
    }
    for (unsigned f = 0; f < 256; ++f) {
        for (unsigned s = 0; s < 4; ++s) {
            uint64_t hi, lo;
            if (!(std::cin >> std::hex >> hi >> lo) ||
                !replay((Word(hi) << 64) | lo, f, s, direct)) {
                std::cerr << "Failure at opcode " << f << ", input " << s << "\n";
                return 1;
            }
        }
    }
    if ((std::cin >> std::ws).peek() != EOF) {
        std::cerr << "Unexpected extra cases\n";
        return 1;
    }
    std::cout << "Verified 1024 inputs and all four output writes per packet.\n";
}
