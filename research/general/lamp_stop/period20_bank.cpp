// Evolve the exact 128 cells on rays -78 through 49 of four Rule 30 banks.
// Input consists of four initial 128-bit strings in increasing site order,
// then any nondecreasing list of sample times. No resets or interventions.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

using Word = std::uint64_t;

#if defined(__AVX2__) && (defined(__GNUC__) || defined(__clang__))
using Batch = Word __attribute__((vector_size(32)));
#else
using Batch = std::array<Word, 4>;
#endif

struct Strip {
    Batch lo{}, hi{};

    // The eastern period 01110 begins at ray 27 at tick zero. It advances
    // two sites per tick in this frame. Only rays 50 and 51 enter the strip.
    static constexpr Word boundary(unsigned t) {
        auto east = [t](unsigned j) { return "01110"[(j-27+10-2*t)%5] == '1'; };
        return (Word(east(50)) << 62) | (Word(east(50) || east(51)) << 63);
    }

    void step(Word supply) {
#if defined(__AVX2__) && (defined(__GNUC__) || defined(__clang__))
        lo ^= (lo >> 1) | (lo >> 2) | (hi << 63) | (hi << 62);
        hi ^= (hi >> 1) | (hi >> 2) | supply;
#else
        for (unsigned i = 0; i < lo.size(); ++i) {
            Word a = lo[i], b = hi[i];
            lo[i] = a ^ ((a >> 1) | (a >> 2) | (b << 63) | (b << 62));
            hi[i] = b ^ ((b >> 1) | (b >> 2) | supply);
        }
#endif
    }

    void advance(Word& time, Word end) {
        while (time < end && time % 5) {
            step(boundary(time % 5));
            ++time;
        }
        while (end-time >= 5) {
            step(boundary(0));
            step(boundary(1));
            step(boundary(2));
            step(boundary(3));
            step(boundary(4));
            time += 5;
        }
        while (time < end) {
            step(boundary(time % 5));
            ++time;
        }
    }
};

int main() {
    Strip state;
    for (unsigned i = 0; i < 4; ++i) {
        std::string row;
        if (!(std::cin >> row) || row.size() != 128 ||
            row.find_first_not_of("01") != std::string::npos) return 2;
        for (unsigned j = 0; j < row.size(); ++j) {
            Word bit = Word(row[j] == '1') << (j % 64);
            if (j < 64) state.lo[i] |= bit;
            else state.hi[i] |= bit;
        }
    }
    Word time = 0, end;
    while (std::cin >> std::ws && std::cin.peek() != std::char_traits<char>::eof()) {
        if (std::cin.peek() == '-' || !(std::cin >> end) || end < time) return 2;
        state.advance(time, end);
        std::cout << time;
        for (unsigned i = 0; i < 4; ++i) {
            std::cout << ' ';
            for (Word bits : {Word(state.lo[i]), Word(state.hi[i])})
                for (unsigned j = 0; j < 64; ++j)
                    std::cout << ((bits >> j) & 1);
        }
        std::cout << '\n';
    }
}
