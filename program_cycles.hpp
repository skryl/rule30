#pragma once
// Return maps for the six cells immediately left of a periodic program.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

namespace periods {
using Word = std::uint64_t;
#if defined(__AVX512F__)
constexpr int lanes = 8;
#elif defined(__AVX2__)
constexpr int lanes = 4;
#else
constexpr int lanes = 1;
#endif
using Batch = Word __attribute__((vector_size(lanes * sizeof(Word))));

template<int Depth> using Orbits = std::array<std::vector<Word>, Depth+1>;

inline Word advance(Word x) {
    return x ^ ((x >> 1) | (x >> 2));
}

struct Map {
    unsigned a,b,c,d,e,z;
};

// Reindex a truth table by the permutation of A,B,C,D in one tick.
inline int rotate_table[4][65536];

inline void init() {
    for (int s = 0; s < 4; ++s) {
        for (int h = 0; h < 65536; ++h) {
            int n = 0;
            for (int i = 0; i < 16; ++i) {
                int a = 4*i + ((s & 1) << 1) + (s >> 1);
                int j = ((a ^ ((a << 1) | (a << 2))) >> 2) & 15;
                n |= ((h >> i) & 1) << j;
            }
            rotate_table[s][h] = n;
        }
    }
}


// At the start of a round A is the register closest to the program.
// One tick changes the reference phase by conjugating the whole return
// permutation. Keep the XOR changes of B,C,D,E over sixteen input lanes
// and of Z over all thirty-two possibilities for A through E.
struct Toggles {
    unsigned b, c, d, e, z;
    explicit Toggles(Map m) : b(m.b^0xcccc), c(m.c^0xf0f0), d(m.d^0xff00),
                              e(m.e), z(m.z) {}

    void rotate(Word x, bool flipA) {
        auto *p = rotate_table[x & 3];
        constexpr unsigned A = 0xaaaa, B = 0xcccc, C = 0xf0f0, D = 0xff00;
        unsigned rb = b ^ ((x & 1) || !flipA ? 0 : 65535);
        unsigned rc = c ^ (A | B) ^ ((flipA ? A^65535 : A) | (B^b));
        unsigned rd = d ^ (B | C) ^ ((B^b) | (C^c));
        unsigned re = e ^ (C | D) ^ ((C^c) | (D^d));
        unsigned low = (z&65535) ^ D ^ ((D^d) | e);
        unsigned high = (z>>16) ^ 65535 ^ ((D^d) | (65535^e));
        unsigned swap = (low^high) & (C | D);
        z = unsigned(p[low^swap]) | (unsigned(p[high^swap]) << 16);
        b = p[rb]; c = p[rc]; d = p[rd]; e = p[re];
    }
};

template<int Depth, class Visitor>
void examine(Batch x, int size, int exponent, Orbits<Depth> &next, Visitor &visit) {
    Batch zero{}, y = x;
    Batch a = zero | 0xaaaa, b = zero | 0xcccc;
    Batch c = zero | 0xf0f0, d = zero | 0xff00, z{};
    Batch w{}; Batch flags=zero|(Word(65535)<<16);
    int period = 1 << exponent;
    for (int t = 0; t < period; ++t) {
        Batch e=flags ^ (z | (z<<16));
        w ^= e | d | (d<<16);
        z ^= d | c;
        d ^= b | c;
        c ^= a | b;
        b ^= a | ((zero - (y & 1)) & 65535);
        a ^= (zero - ((y | (y >> 1)) & 1)) & 65535;
        y ^= (y >> 1) | (y >> 2);
    }
    for (int i = 0; i < size; ++i) {
        assert(x[i] == y[i]);
        // Prepending one site gives two period-p orbits if A returns.
        // Otherwise the extensions are phases of a single period-2p orbit.
        if (a[i] == 0xaaaa) {
            next[exponent].push_back(2*x[i]);
            next[exponent].push_back(2*x[i] + 1);
        } else if (exponent < Depth) {
            next[exponent + 1].push_back(2*x[i]);
        }
        Map m{unsigned(a[i]),unsigned(b[i]),unsigned(c[i]),unsigned(d[i]),unsigned(z[i]),unsigned(w[i])};
        visit(x[i], exponent, m);
    }
}

template<int Depth, class Visitor, class Stop>
void search(int widthLimit, Visitor visit, Stop done) {
    init();
    Orbits<Depth> current;
    current[0].push_back(1);
    for (int width = 1; width <= widthLimit; ++width) {
        Orbits<Depth> next;
        for (int e = 0; e <= Depth; ++e) {
            auto &v = current[e];
            for (std::size_t j = 0; j < v.size(); j += lanes) {
                Batch x{};
                int size = std::min<std::size_t>(lanes, v.size() - j);
                std::memcpy(&x, v.data() + j, size * sizeof(Word));
                examine<Depth>(x, size, e, next, visit);
            }
        }
        if (done(width)) return;
        current.swap(next);
    }
}
}  // namespace periods
