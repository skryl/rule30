// Two independent operations. Inverse preparation sees a specified clock.
// Replay sees only a literal seed, detector coordinates and sample requests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;

void advance(Word* cells, std::size_t end) {
    for (std::size_t j = 0; j < end; ++j) {
        Word a = cells[j], b = cells[j+1];
        cells[j] = a ^ ((a >> 1) | (a >> 2) | (b << 63) | (b << 62));
    }
}

int main() {
    std::ios::sync_with_stdio(false);
    std::size_t n, ticks, requests;
    char mode;
    if (!(std::cin >> mode >> n >> ticks >> requests)) return 1;
    if (mode == 'P') {
        std::vector<unsigned> drive(requests);
        if (!requests) return 2;
        for (auto& d : drive) if (!(std::cin >> d) || d > 3) return 3;
        std::array<unsigned char, 1024> table{};
        for (unsigned i = 0; i < table.size(); ++i) {
            unsigned r = i & 768;
            for (int j = 7; j >= 0; --j)
                r |= (((i >> j) & 1) ^ !!((r >> (j+1)) & 3)) << j;
            table[i] = r & 255;
        }
        std::vector<unsigned char> row(n);
        if (std::cin.get() != '\n' ||
            !std::cin.read(reinterpret_cast<char*>(row.data()), n)) return 4;
        for (auto t = ticks; t > 0; --t) {
            unsigned carry = drive[(t-1) % requests] << 8;
            for (auto& b : row) {
                b = table[carry | b];
                carry = (b & 3) << 8;
            }
        }
        std::cout.write(reinterpret_cast<const char*>(row.data()), n);
        return 0;
    }
    const bool alarm = mode == 'R';
    if ((!alarm && mode != 'S') || !n) return 5;
    struct Probe { std::size_t t, index, edit; };
    std::vector<Probe> sample(requests);
    for (auto& p : sample)
        if (!(std::cin >> p.t >> p.index >> p.edit) || p.index >= n*64 || p.edit > 1) return 6;
    if (std::cin.get() != '\n') return 7;
    std::vector<Word> row(n+1);
    for (std::size_t j = 0; j < n; ++j) {
        unsigned char buffer[8];
        if (!std::cin.read(reinterpret_cast<char*>(buffer), 8)) return 8;
        for (unsigned k = 0; k < 8; ++k) row[j] |= Word(buffer[k]) << (8*k);
    }
    auto window = [&](std::size_t k) {
        auto d = k%64;
        auto a = row[k/64] >> d;
        if (d > 56) a |= row[k/64+1] << (64-d);
        return a & 255;
    };
    if (alarm && ticks >= n*64) return 9;
    std::size_t probe = 0;
    for (std::size_t t = 0; t <= ticks; ++t) {
        while (probe < requests && sample[probe].t == t) {
            auto p = sample[probe++];
            row[p.index/64] ^= Word(p.edit) << (p.index%64);
            std::cout << 'B' << ' ' << (window(p.index) & 15) << '\n';
        }
        // Bit zero is initially at site -ticks-7. The detector is fixed.
        if (alarm && window(ticks-t) == 0x2a) std::cout << 'H' << ' ' << t << '\n';
        // Once all probes have been read, discard cells which cannot
        // reach the fixed window before the end of this replay.
        const auto end = !alarm || probe < requests ? n : std::min(n, (2*(ticks-t)+7)/64+1);
        advance(row.data(), end);
    }
    return probe == requests ? 0 : 10;
}
