// Independent replay for FORWARD_CHAIN.md. Compile with
// g++ -O3 -march=native -std=c++17 tests/native/forward_chain_replay.cpp
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string_view>

using U = uint64_t;

// All 512 assignments of the selector and two four-bit records.
// Each word is one cell, suitable for AVX-512 with -march=native.
struct alignas(64) Word {
    std::array<U, 8> data{};
    Word operator^(const Word& y) const {
        Word z;
        for (int l = 0; l < 8; ++l) z.data[l] = data[l] ^ y.data[l];
        return z;
    }
    Word operator|(const Word& y) const {
        Word z;
        for (int l = 0; l < 8; ++l) z.data[l] = data[l] | y.data[l];
        return z;
    }
    Word operator&(const Word& y) const {
        Word z;
        for (int l = 0; l < 8; ++l) z.data[l] = data[l] & y.data[l];
        return z;
    }
    bool operator!=(const Word& y) const { return data != y.data; }
    void set(int i) { data[i / 64] |= U(1) << (i % 64); }
    bool get(int i) const { return (data[i / 64] >> (i % 64)) & 1; }
};
Word fixed(bool b) {
    Word z;
    if (b) z.data.fill(~U(0));
    return z;
}
Word variable(int bit) {
    Word z;
    for (int i = 0; i < 512; ++i) if ((i >> bit) & 1) z.set(i);
    return z;
}
using Row = std::vector<Word>;
using Cells = std::array<Word, 4>;

void emit(Row& row, U word, int width) {
    for (int i = 0; i < width; ++i) row.push_back(fixed((word >> i) & 1));
}
Row record(const Cells& d, int gap) {
    Row x;
    emit(x, 0x300a04181020480ULL, 59);
    x[0] = d[0]; x[6] = d[1]; x[30] = d[2]; x[33] = d[3];
    emit(x, 0x322, 12);
    x.resize(x.size() + 3*gap + 1);
    emit(x, 0x681c, 17);
    return x;
}

// H is the literal forward equation. To undo it, solve the same
// equation for the missing ray, starting at the zero boundary.
Row evolve(const Row& x, bool forward) {
    Row y(x.size());
    Word a, b;
    for (size_t j = 0; j < x.size(); ++j) {
        y[j] = x[j] ^ (a | b);
        a = b;
        b = forward ? x[j] : y[j];
    }
    return y;
}
void append(Row& x, const Row& rest) {
    Row tail = evolve(rest, true);
    x.insert(x.end(), tail.begin(), tail.end());
}
Word select(const Cells& d, const Word& s) {
    Word yes = (d[0] & d[1]) ^ fixed(true);
    return (yes & s) | ((d[2] | d[3]) & (s ^ fixed(true)));
}
bool check(const std::array<Row, 7>& rows, int i, int phase, const Cells& c, int gap,
           const Word& s) {
    Row raw = record(c, gap);
    for (size_t k = 0; k < raw.size(); ++k)
        if (rows[phase][i+k] != raw[k]) return false;
    auto& y = rows[phase+1];
    auto& z = rows[phase+4];
    auto& w = rows[phase+5];
    if (y[i+8] != ((c[0] & c[1]) ^ fixed(true)) || y[i+34] != (c[2] | c[3])) return false;
    Word v = select(c, s);
    if (z[i+4] != s || z[i+57] != v || z[i+71] != v || w[i+raw.size()+4] != v) return false;
    for (int k = 0; k <= gap; ++k) if (w[i+71+3*k] != v) return false;
    return true;
}

// Closed prefixes allow exact forward checks without computing
// unobserved cells. The first recorded operand pairs are 11 and 00.
bool direct(const std::array<Row, 7>& rows, bool wide) {
    using X = __uint128_t;
    const int width = wide ? 100 : 80;
    const X mask = (X(1) << width) - 1;
    X want[6] = {};
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < width; ++j)
            want[i] |= X(rows[i][j].get(0x173)) << j;
    X x = want[0];
    U t = 0;
    for (int p = 28; p <= (wide ? 39 : 28); ++p) {
        const U period = U(1) << p;
        for (; t < period - 5; ++t) x ^= (x << 1) | (x << 2);
        bool ok = true;
        for (int i = 5; i >= 0; --i) {
            if ((x & mask) != want[i]) ok = false;
            if (i != 0) x ^= (x << 1) | (x << 2);
        }
        t = period;
        if (ok) {
            std::cout << "Direct match, " << width << " rays and "
                      << period << " ticks.\n";
            return true;
        }
    }
    return false;
}

bool run(int gap, int next, bool wide) {
    Word s = variable(8);
    Cells a{variable(0), variable(1), variable(2), variable(3)};
    Cells b{variable(4), variable(5), variable(6), variable(7)};
    Cells c{fixed(true), fixed(true), fixed(true), fixed(false)};
    Row x = record(a, gap);
    Row y = record(b, next);
    append(y, record(c, 0));
    append(x, y);
    std::array<Row, 7> r;
    for (int j = 0; j < 6; ++j) {
        bool low = (0x19 >> j) & 1;
        bool high = (0x32 >> j) & 1;
        r[0].push_back(fixed(low) ^ (s & fixed(low != high)));
    }
    r[0].insert(r[0].end(), x.begin(), x.end());
    for (int k = 0; k < 6; ++k) r[k+1] = evolve(r[k], false);
    int second = 95 + 3*gap;
    if (!check(r, 6, 0, a, gap, s) || !check(r, second, 1, b, next, select(a, s)))
        return false;
    if (!gap && !next && !direct(r, wide)) return false;
    for (bool v : {false, true}) {
        r[4][77] = fixed(v);
        r[5] = evolve(r[4], false);
        r[6] = evolve(r[5], false);
        for (int k = 0; k <= gap; ++k)
            if (r[5][77+3*k] != fixed(v)) return false;
        if (!check(r, second, 1, b, next, fixed(v))) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    const bool wide = argc == 2 && std::string_view(argv[1]) == "--direct";
    if (argc != 1 && !wide) return 2;
    for (int g : {0, 1, 7, 137})
        for (int h : {0, 1, 7, 137})
            if (!run(g, h, wide)) {
                std::cerr << "Failed on gaps " << g << ", " << h << "\n";
                return 1;
            }
    std::cout << "Verified 8192 links and 16384 one-bit diagnostics.\n";
}
