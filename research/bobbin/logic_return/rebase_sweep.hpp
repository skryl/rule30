// Shared four-high transfer table for tests on the five-rule FIFO.
#ifndef RULE30_REBASE_SWEEP_HPP
#define RULE30_REBASE_SWEEP_HPP
#include "tail_pulse.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>

namespace rebase {
using std::string;
using pulse::image;
using pulse::shift;
using pulse::translate;

// This is a resource guard, never a pruning condition.
constexpr int capacity = 20000;
using Buffer = std::array<char, 2*capacity>;

struct Packet {
    std::array<char, 8> output{};
    int phase, length;
};

// Four input highs give at most eight output highs. Packet composition
// threads the exact phase and makes no hypothesis on controller timing.
struct Sweeper {
    Packet table[5][625];

    Sweeper() {
        for (int p = 0; p < 5; ++p) {
            for (int code = 0; code < 625; ++code) {
                string w;
                int u = code;
                for (int j = 0; j < 4; ++j, u /= 5) w += char('0'+u%5);
                auto z = translate(image(w), p);
                Packet &t = table[p][code];
                std::copy(z.begin(), z.end(), t.output.begin());
                t.phase = (p+shift(w))%5;
                t.length = int(z.size());
            }
        }
    }

    int sweep(int &p, const char *x, int n, char *y) const {
        int size = 0;
        while (n >= 4) {
            int index = 125*(x[3]-'0') + 25*(x[2]-'0') + 5*(x[1]-'0') + x[0]-'0';
            const Packet &a = table[p][index];
            std::memcpy(y+size, a.output.data(), 8);
            size += a.length;
            p = a.phase;
            x += 4;
            n -= 4;
        }
        for (int j = 0; j < n; ++j) {
            int d = x[j]-'0';
            if (d == 3) {
                p = (p+1)%5;
            } else {
                y[size++] = char('0'+(p+"02102"[d]-'0')%5);
                if (d == 4) y[size++] = char('0'+(p+3)%5);
            }
        }
        if (size > capacity) throw std::length_error("sweep exceeded buffer");
        return size;
    }
};

// Are all the blocks translates of the preceding block by s?
inline bool staircase(const char *x, int n, int width, int s) {
    for (int j = width; j < n; ++j)
        if (x[j] != '0'+(x[j-width]-'0'+s)%5) return false;
    return true;
}

}  // namespace rebase
#endif
