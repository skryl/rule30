// Search all 4,096 autonomous coupled register commands.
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
constexpr int max_exponent = 10;
constexpr int program_bits = 36;
using Orbits = std::array<std::vector<Word>, max_exponent + 1>;
Word result[4096]{};
int found = 0;

Word advance(Word x) {
    return x ^ ((x >> 1) | (x >> 2));
}

struct Map {
    unsigned a,b,c,d,e,z;
};

// Reindex a truth table by the permutation of A,B,C,D in one tick.
int rotate_table[4][65536];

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
}

// Moving to the next phase conjugates the map by a physical tick.
// Only the last register needs full 32-lane truth tables.
void phases(Word x, int exponent, Map m) {
    if (exponent != max_exponent) return;
    if (m.a != 0x5555 || (m.b != 0x6666 && m.b != 0x9999)) return;
    const unsigned a=0xaaaa,b=0xcccc,c=0xf0f0,d=0xff00;
    unsigned fb=m.b^b,fc=m.c^c,fd=m.d^d,g=m.e,fw=m.z;
    for (int i=0; i<(1<<exponent); ++i) {
        if (fb==0x5555 && fc==0) {
            for (unsigned c0=0; c0<2; ++c0) {
                if ((g>>(4*c0))&0x0f0f) continue;
                for (unsigned e0=0; e0<2; ++e0) {
                    unsigned z=fw>>(4*c0+16*e0);
                    unsigned id=((fd>>(4*c0))&15) | ((z&15)<<4) | (z&0xf00);
                    if (!result[id]) {
                        result[id]=(x<<2) | (e0<<1) | c0;
                        ++found;
                    }
                }
            }
        }
        auto *p=rotate_table[x&3];
        unsigned rB=fb^(x&1 ? 0 : 65535);
        unsigned rC=fc^((a|b)^((a^65535)|(b^fb)));
        unsigned rD=fd^((b|c)^((b^fb)|(c^fc)));
        unsigned rZ=g^((c|d)^((c^fc)|(d^fd)));
        unsigned cl=(fw&0xffff)^d^((d^fd)|g);
        unsigned ch=(fw>>16)^0xffff^((d^fd)|(0xffff^g));
        unsigned swap=(cl^ch)&(c|d);
        fw=unsigned(p[cl^swap]) | (unsigned(p[ch^swap])<<16);
        fb=p[rB]; fc=p[rC]; fd=p[rD]; g=p[rZ];
        x=advance(x);
    }
}

void examine(Batch x, int size, int exponent, Orbits &next) {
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
        } else if (exponent < max_exponent) {
            next[exponent + 1].push_back(2*x[i]);
        }
        Map m{unsigned(a[i]),unsigned(b[i]),unsigned(c[i]),unsigned(d[i]),unsigned(z[i]),unsigned(w[i])};
        phases(x[i], exponent, m);
    }
}
}  // namespace

int main() {
    init();
    Orbits current;
    current[0].push_back(1);
    for (int width = 1; width <= program_bits && found != 4096; ++width) {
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
        std::cerr << width << " cells, " << found << " programs\n";
    }
    if (found != 4096) return 1;
    for (int i=0; i<4096; ++i) std::cout << i << ' ' << result[i] << '\n';
}
