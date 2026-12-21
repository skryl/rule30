// Find cyclic moving frames by tracing columns back from the four-site supply.
// Build with g++ -O3 -std=c++20 -march=native stride_search.cpp -o /tmp/stride
// Example /tmp/stride 16 341 --emit > /tmp/origins
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

template<unsigned p>
struct Reverse {
    static constexpr Word mask = (Word{1} << p) - 1;
    static constexpr unsigned levels = std::countr_zero(p) + 1;

    // One bit per turn, with four consecutive columns b,c,d,e in a word.
    static Word rot(Word b, unsigned k = 1) {
        return ((b >> k) | (b << (p - k))) & mask;
    }

    static bool valid(Word state) {
        Word b = state & mask, c = (state >> p) & mask;
        Word d = (state >> (2*p)) & mask, e = state >> (3*p);
        Word guard = b | (c ^ d);
        return ((e ^ rot(b) ^ (b & ~(c ^ d))) & guard) == 0;
    }

    // Row j of this table applies when rotations by 2^j preserve the
    // existing columns. Choose just the least of the equivalent new
    // columns. A nonzero entry is one plus the new log2(period).
    std::array<std::vector<unsigned char>, levels> table;
    Reverse() {
        for (unsigned j = 0; j < levels; ++j) {
            table[j].resize(mask+1);
            for (Word x = 0; x <= mask; ++x) {
                unsigned d = 1U << j;
                while (rot(x, d) != x) d *= 2;
                table[j][x] = 1 + std::countr_zero(d);
                for (unsigned k = 1U << j; k < d; k += 1U << j) {
                    if (rot(x, k) < x) {
                        table[j][x] = 0;
                        break;
                    }
                }
            }
        }
    }

    using Layer = std::array<std::vector<Word>, levels>;

    void search(unsigned width, bool emit) const {
        Layer layer, prior;
        for (Word x = 0; x <= mask; ++x) {
            Word state = (mask << (3*p)) | x;
            if (table[0][x] && valid(state))
                layer[table[0][x]-1].push_back(state);
        }
        Word total = 0;
        unsigned last = 0, first = 0;
        for (unsigned w = 1; w <= width; ++w) {
            for (auto& v : prior) v.clear();
            for (unsigned j = 0; j < levels; ++j) {
                for (Word state : layer[j]) {
                    Word b = state & mask, c = (state >> p) & mask;
                    Word d = (state >> (2*p)) & mask, e = state >> (3*p);
                    Word free = b | (c ^ d);
                    if (free == mask && j == levels-1) {
                        if (!first) first = w;
                        last = w;
                        total += p;
                        if (emit) std::cout << w << ' ' << state << '\n';
                    }
                    // An earlier 001 boundary already contributes this
                    // solution. Extending it only pads the width by four.
                    if (!b && !c && d == mask) continue;

                    // Introduce a preceding column a. When c=d and b=0
                    // it has to equal e XOR rot(b). For the new column
                    // itself to have a predecessor, differing b,c also
                    // force the NEXT bit of a to equal the current d.
                    Word fixed = (e ^ rot(b)) & ~free;
                    Word pins = rot(b ^ c, p-1), data = rot(d, p-1);
                    if (pins & ~free & (fixed ^ data)) continue;
                    fixed |= pins & data;
                    free &= ~pins;
                    Word prefix = (state & ((Word{1} << (3*p))-1)) << p;
                    for (Word z = free;; z = (z-1) & free) {
                        Word a = z | fixed, candidate = prefix | a;
                        if (valid(candidate) && table[j][a])
                            prior[table[j][a]-1].push_back(candidate);
                        if (!z) break;
                    }
                }
            }
            layer.swap(prior);
            if (std::all_of(layer.begin(), layer.end(),
                            [](const auto& v) { return v.empty(); })) break;
        }
        Word remaining = 0;
        for (auto& v : layer) remaining += v.size();
        std::cerr << "period " << p << " through width " << width
                  << " phases " << total << " first " << first << " last " << last
                  << " frontier " << remaining << '\n';
    }
};

int main(int argc, char** argv) try {
    if (argc < 3 || argc > 4 || (argc == 4 && std::string(argv[3]) != "--emit"))
        throw std::invalid_argument("usage: stride-search 8|16 WIDTH [--emit]");
    int width = std::stoi(argv[2]);
    if (width <= 0) throw std::invalid_argument("expected a positive width");
    switch (std::stoi(argv[1])) {
        case 8: Reverse<8>().search(width, argc == 4); break;
        case 16: Reverse<16>().search(width, argc == 4); break;
        default: throw std::invalid_argument("period must be 8 or 16");
    }
} catch (const std::exception& err) {
    std::cerr << err.what() << '\n';
    return 1;
}
