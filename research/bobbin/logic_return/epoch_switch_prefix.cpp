// Run a closed prefix of the moving Rule 30 frame. Input lines give a
// 27-bit payload and a number of 12,288-tick commands. Each output line
// includes the starting payload and every subsequent command boundary.
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>

using Word = std::uint64_t;

int main() {
    constexpr std::string_view wind = "00010110110000101101";
    constexpr Word mask = (Word{1} << wind.size()) - 1;
    constexpr Word header = 15981 | (Word{2204233} << 14);
    constexpr Word header_mask = (Word{1} << 37) - 1;
    Word east = 0;
    for (unsigned j = 0; j < wind.size(); ++j)
        east |= Word(wind[j] == '1') << j;
    const Word start = east;
    std::array<Word, 12288> boundary;
    for (Word& c : boundary) {
        // At tick t the first two omitted sites are t+1 and t+2.
        c = Word((east & 3) != 0) | ((east & 1) << 1);
        const Word wrap = east | (east << wind.size());
        east ^= ((wrap >> 1) | (wrap >> 2)) & mask;
    }
    if (east != start) return 1;

    Word payload;
    while (std::cin >> payload) {
        int commands;
        if (!(std::cin >> commands) || commands < 0 || payload >> 27) return 2;
        Word row = header | (payload << 37);
        std::cout << payload;
        for (int k = 0; k < commands; ++k) {
            for (Word c : boundary)
                row ^= (row << 1) | (row << 2) | c;
            if ((row & header_mask) != header) return 3;
            std::cout << ' ' << (row >> 37);
        }
        std::cout << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
