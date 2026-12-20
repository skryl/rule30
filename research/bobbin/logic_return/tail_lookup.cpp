// Reproduce the 8- and 16-address programs, then check every selected
// program independently with full-width, vectorizable certainty masks.
// Build with c++ -O3 -std=c++20 -march=native tail_lookup.cpp -o /tmp/tail_lookup
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
using std::array;
using std::string;
using std::string_view;
using Bits = std::uint32_t;
using Word = std::uint64_t;

constexpr string_view pulse = "200212201220";
constexpr string_view fence = "20020201222121222012201220";
constexpr int extent(bool b) { return b ? 20 : 14; }
constexpr Bits literal(bool b) { return b ? 0xf8ba8u : 0x3e28u; }

struct Plan {
    int addresses, width, ticks, tail;
    string_view front;
};

constexpr Plan small{8, 794, 580, 20, "10011100100011111000110111"};
constexpr Plan large{16, 2084, 1478, 26,
    "11100110011111100111111101111111101111110011110111110000011111111111111000011111111001011"};

// Only the suffix following the complete leading Q pulses is stored.
// The record itself returns after Q, so these pulses can be moved past it.
struct History {
    static constexpr int capacity = 512;
    int skipped = 0, length = 0;
    array<unsigned char, capacity> trit{};

    History extend(bool b) const {
        History h;
        const int rays = extent(b);
        const Bits mask = (1u << rays)-1;
        Bits high = literal(b);
        for (int t = 0; t < length; ++t) {
            h.trit[t] = std::min(2u, high >> (rays-2));
            const Bits x = (high << 2) | trit[t];
            high = (high ^ (x | (x >> 1))) & mask;
        }
        // No trit after 'length' is assumed. Retain only forced bits.
        Bits low = mask ^ high;
        int end = length;
        while (end < capacity) {
            if (high >> (rays-1)) h.trit[end++] = 2;
            else if ((low >> (rays-1)) && (((low | high) >> (rays-2)) & 1))
                h.trit[end++] = (high >> (rays-2)) & 1;
            else break;
            const Bits on = (high << 1) | (high << 2);
            const Bits off = (low << 1) & (low << 2);
            const Bits prev = high;
            high = (high & off) | (low & on);
            low = (low & off) | (prev & on);
        }
        int j = 0;
        while (j < end && h.trit[j] == pulse[j % 12]-'0') ++j;
        j -= j % 12;
        h.skipped = skipped + j;
        h.length = end-j;
        for (int t = 0; t < h.length; ++t) h.trit[t] = h.trit[t+j];
        return h;
    }

    static History start(const Plan &p) {
        History h;
        for (char t : fence) h.trit[h.length++] = t-'0';
        for (char b : p.front) h = h.extend(b == '1');
        return h;
    }
};

struct Search {
    const Plan &plan;
    array<Bits, 65536> programs{};
    int count = 0, tried = 0;

    void visit(const History &h, int i, int left, Bits w) {
        if (left < 0 || left > plan.tail-i || count == (1 << plan.addresses)) return;
        if (i == plan.tail) {
            ++tried;
            const int t = plan.ticks-h.skipped;
            if (t < 12*(plan.addresses-1) || t >= h.length) return;
            Bits value = 0;
            for (int a = 0; a < plan.addresses; ++a)
                value |= Bits(h.trit[t-12*a] == 2) << a;
            if (!programs[value]) {
                programs[value] = w;
                ++count;
            }
            return;
        }
        if (left < plan.tail-i) visit(h.extend(false), i+1, left, w);
        if (left > 0) visit(h.extend(true), i+1, left-1, w | (1u << i));
    }
};

// Use separate bit masks for forced ones and forced zeros. This open-edge
// check does not use the search's stripping, clock or width assumptions.
template<int width> struct Replay {
    static constexpr int blocks = (width + 63) / 64;
    using Row = array<Word, blocks+1>;
    Row high{}, low{};

    void step(int trit) {
        high[0] = trit < 0 ? 0 : Word(trit) << 62;
        low[0] = trit < 0 ? 0 : ~high[0];
        Row a, b;
        for (int j = 1; j <= blocks; ++j) {
            const Word on = (high[j] << 1 | high[j-1] >> 63) |
                            (high[j] << 2 | high[j-1] >> 62);
            const Word off = (low[j] << 1 | low[j-1] >> 63) &
                             (low[j] << 2 | low[j-1] >> 62);
            a[j] = (high[j] & off) | (low[j] & on);
            b[j] = (low[j] & off) | (high[j] & on);
        }
        a[0] = b[0] = 0;
        high = a;
        low = b;
    }

    void check(const Plan &plan, Bits word, Bits value) {
        int offset = 0;
        auto append = [&](bool bit) {
            for (int i = 0; i < extent(bit); ++i) {
                if (offset >= width) throw std::runtime_error("strip overflow");
                auto &row = ((literal(bit) >> i) & 1) ? high : low;
                row[1+offset/64] |= Word(1) << (offset%64);
                ++offset;
            }
        };
        for (char bit : plan.front) append(bit == '1');
        for (int i = 0; i < plan.tail; ++i) append((word >> i) & 1);
        if (offset != width) throw std::runtime_error("strip underflow");
        const auto h = high, l = low;
        for (char q : pulse) step(q-'0');
        if (high != h || low != l) throw std::runtime_error("clock failed");
        for (int t = 0; t < plan.ticks; ++t) {
            step(t < int(fence.size()) ? fence[t]-'0' : -1);
            const int delta = plan.ticks-t-1;
            if (delta % 12 || delta/12 >= plan.addresses) continue;
            const Word expect = (value >> (delta/12)) & 1;
            const auto &known = expect ? high : low;
            if (!(known.back() & (Word(1) << ((width-1)%64))))
                throw std::runtime_error("unproved sample");
        }
    }
};

template<int width> int run(const Plan &plan, bool dump) {
    Search s{plan};
    s.visit(History::start(plan), 0, plan.tail/2, 0);
    const int total = 1 << plan.addresses;
    if (s.count != total) throw std::runtime_error("incomplete search");
    for (int i = 0; i < total; ++i) {
        Replay<width>{}.check(plan, s.programs[i], i);
        if (dump) std::cout << i << " " << s.programs[i] << "\n";
    }
    std::cerr << "checked " << total << " truth tables, " << plan.addresses
              << " addresses, " << width << " cells, " << plan.ticks
              << " ticks, " << s.tried << " candidates\n";
    return 0;
}
}

int main(int argc, char **argv) {
    const bool dump = argc == 3 && string_view(argv[2]) == "--dump";
    if (argc == 2 || dump) {
        if (string_view(argv[1]) == "8") return run<small.width>(small, dump);
        if (string_view(argv[1]) == "16") return run<large.width>(large, dump);
    }
    std::cerr << "usage: tail_lookup 8|16 [--dump]\n";
    return 2;
}
