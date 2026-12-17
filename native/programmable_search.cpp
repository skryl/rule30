// Generate all 512 autonomous commands in Rule30/Programmable.lean.
// g++ -std=c++20 -O3 -march=native native/programmable_search.cpp -o programmable_search
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

namespace {
using Word = std::uint64_t;
#if defined(__AVX512F__)
constexpr int lanes = 8;
#elif defined(__AVX2__)
constexpr int lanes = 4;
#else
constexpr int lanes = 1;
#endif
using Batch = Word __attribute__((vector_size(lanes * sizeof(Word))));
constexpr int max_exponent = 11;
constexpr int program_bits = 43;
using Orbits = std::array<std::vector<Word>, max_exponent + 1>;
Word result[2][256]{};
int found = 0;

Word advance(Word x) {
    return x ^ ((x >> 1) | (x >> 2));
}

struct Map {
    // Columns of the permutation on A,B,C,D and the toggle for Z.
    int a, b, c, d, z;

    int at(int i) const {
        return ((a >> i) & 1) | (((b >> i) & 1) << 1) |
               (((c >> i) & 1) << 2) | (((d >> i) & 1) << 3);
    }

    Map square() const {
        Map out{0, 0, 0, 0, z};
        for (int i = 0; i < 16; ++i) {
            int j = at(i);
            out.a |= ((a >> j) & 1) << i;
            out.b |= ((b >> j) & 1) << i;
            out.c |= ((c >> j) & 1) << i;
            out.d |= ((d >> j) & 1) << i;
            out.z ^= ((z >> j) & 1) << i;
        }
        return out;
    }
};

// Reindex a truth table by the permutation of A,B,C,D in one tick.
int rotate_table[4][65536];
int paired[65536];
void init() {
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
    std::fill_n(paired, 65536, -1);
    for (int g = 0; g < 16; ++g) {
        int h = 0;
        for (int i = 0; i < 16; ++i) {
            int j = ((i >> 1) & 1) | ((i >> 2) & 2);
            h |= ((g >> j) & 1) << i;
        }
        paired[h] = g;
    }
}

void record(int mode, int opcode, Word x) {
    if (result[mode][opcode] == 0) {
        result[mode][opcode] = x;
        ++found;
    }
}

void phases(Word x, int period, Map m) {
    if (m.a != 0xaaaa || m.b != 0xcccc || m.c != 0xf0f0) return;
    int f = m.d ^ 0xff00, g = m.z;
    // D may change only according to A,B. This condition is phase invariant.
    if (f != (f & 15) * 0x1111) return;
    for (int i = 0; i < period; ++i) {
        if (f == 0 && (g & 255) == (g >> 8)) record(0, g & 255, x);
        if (paired[g] >= 0) record(1, 16*(f & 15) + paired[g], x);
        if (f == 0 && (g == 0 || g == 65535)) break;
        // Moving forward one tick conjugates the return map. Z's update
        // sees the D toggle precisely when the old C is zero.
        g = rotate_table[x & 3][g ^ (f & 0x0f0f)];
        f = rotate_table[x & 3][f];
        x = advance(x);
    }
}

void examine(Batch x, int size, int exponent, Orbits &next) {
    Batch zero{}, y = x;
    Batch a = zero | 0xaaaa, b = zero | 0xcccc;
    Batch c = zero | 0xf0f0, d = zero | 0xff00, z{};
    int period = 1 << exponent;
    for (int t = 0; t < period; ++t) {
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
        } else if (exponent < max_exponent) {
            next[exponent + 1].push_back(2*x[i]);
        }
        Map m{int(a[i]), int(b[i]), int(c[i]), int(d[i]), int(z[i])};
        if (max_exponent - exponent > 4) continue;  // The 32nd power is identity.
        for (int k = exponent; k < max_exponent; ++k) m = m.square();
        phases(x[i], period, m);
    }
}
}  // namespace

int main() {
    init();
    Orbits current;
    current[0].push_back(1);
    for (int width = 1; width <= program_bits && found != 512; ++width) {
        Orbits next;
        for (int e = 0; e <= max_exponent; ++e) {
            auto &v = current[e];
            for (std::size_t j = 0; j < v.size(); j += lanes) {
                Batch x{};
                int size = std::min<std::size_t>(lanes, v.size() - j);
                std::memcpy(&x, v.data() + j, size * sizeof(Word));
                examine(x, size, e, next);
            }
        }
        current.swap(next);
        std::cerr << width << " program cells, " << found << " commands\n";
    }
    if (found != 512) return 1;
    for (int m = 0; m < 2; ++m) {
        for (int op = 0; op < 256; ++op)
            std::cout << m << ' ' << op << ' ' << result[m][op] << '\n';
    }
}
