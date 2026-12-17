// Compact blank-depth meters for the Guard packets.
// Build with c++ -O3 -std=c++17 native/copper_guard_meter.cpp -o /tmp/guard-meter.
// This is a projection of one ordinary orbit. The compact panel has no
// program header. Launch ages select validation rows, never counter inputs.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Bits = unsigned __int128;
using Tick = std::uint64_t;
constexpr int source = 124;  // ray -2 in the interval -126 through +1
constexpr Tick period = 32;

Tick launch(unsigned address, const std::string& word) {
    Tick body = 0;
    for (auto i = word.rbegin(); i != word.rend(); ++i)
        body = 8*body + (*i == '0' ? 4 : 6);
    return (body+1) << address;
}

int depth(Bits x) {
    if (!((x >> source) & 1)) throw std::runtime_error("missing source");
    x &= (Bits(1) << source)-1;
    if (!x) throw std::runtime_error("projection too narrow");
    auto upper = std::uint64_t(x >> 64);
    int zeros = upper ? __builtin_clzll(upper) : 64+__builtin_clzll(std::uint64_t(x));
    return source-127+zeros;
}

void replay(bool mark) {
    const std::string word = mark ? "0011" : "0010";
    std::array<Tick, 5> ages{};
    for (unsigned i=0; i<4; ++i) ages[i] = launch(3*i, word.substr(i));
    ages[4] = launch(12, mark ? "1110" : "");
    Bits x = Bits(3) << 126;  // 11 on zeros, at rays 0 and 1
    auto step = [&]() { x ^= (x >> 1) | (x >> 2); };
    for (Tick t=0; t<period*ages[0]+1; ++t) step();

    std::array<unsigned char, source+1> meter{};
    int largest = 0;
    Tick first = 0;
    unsigned row = 0;
    for (Tick age=ages[0]; age<=ages[4]; ++age) {
        if (age != ages[0]) {
            for (Tick t=0; t<period; ++t) step();
            int d = depth(x);
            if (d > largest) largest = d;
            // The counts decrease with depth. Once one saturates,
            // all smaller depths have already saturated.
            for (int i=d; i>0 && meter[i]<156; --i) {
                ++meter[i];
                if (meter[i] == 155 && !first) first = period*(age-ages[0]);
            }
        }
        if (age != ages[row]) continue;
        bool high = false;
        std::cout << word << " pop " << row << " elapsed " << period*(age-ages[0])
                  << " high depths";
        for (int d=1; d<=largest; ++d) {
            if (meter[d] != 155) continue;
            high = true;
            std::cout << ' ' << d;
        }
        std::cout << '\n';
        if (high != (mark && row==4)) throw std::runtime_error("wrong verdict");
        ++row;
    }
    if (row != 5 || !first) throw std::runtime_error("incomplete replay");
    std::cout << word << " first unqualified high " << first
              << " maximum observed depth " << largest << '\n';
}

int main() {
    replay(false);
    replay(true);
}
