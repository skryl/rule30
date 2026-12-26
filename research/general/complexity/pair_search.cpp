// Search for five-cell NAND arrivals from two literal sites on the blue wave.
// Each nibble carries four distinct ordinary orbits in order 00, 10, 01, 11.
// In the eastbound frame each new cell depends on itself and two eastern cells.
#include "../../../native/simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr char supply[] = "0100001111010101111011101001101011001110110001110101001011010101011";
constexpr int period = 536;
struct Candidate { int phase, first, second; };

template<class V>
__attribute__((always_inline)) inline void search(int m, int limit) {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 16*lanes;
    int wave[period+1][67];
    for (int j=0; j<67; ++j) wave[0][j] = supply[j]-'0';
    for (int k=0; k<period; ++k)
        for (int j=0; j<67; ++j)
            wave[k+1][j] = wave[k][j] ^ (wave[k][(j+1)%67] | wave[k][(j+2)%67]);
    for (int j=0; j<67; ++j)
        if (wave[period][j] != wave[0][j]) throw std::logic_error("invalid period");

    std::vector<Candidate> trials;
    for (int i=0; i<67; ++i)
        for (int a=1; a<m; ++a) if (wave[0][(i+a)%67])
            for (int b=a+1; b<m; ++b) if (wave[0][(i+b)%67])
                trials.push_back({i,a,b});

    for (int j=0; j<int(trials.size()); j+=batch) {
        int count = std::min(batch, int(trials.size())-j);
        std::array<Cell<V>,72> cells;
        alignas(64) V signal[period][2], earlier[64];
        for (int h=0; h<m+4; ++h) {
            U words[lanes]{};
            for (int r=0; r<count; ++r) {
                auto c = trials[j+r];
                int b = h==c.first ? 10 : h==c.second ? 12 : 15*wave[0][(h+c.phase)%67];
                words[r/16] |= U(b)<<(4*(r%16));
            }
            std::memcpy(&cells[h].value, words, sizeof(V));
        }
        for (int t=0; t<period; ++t) for (int h=0; h<2; ++h) {
            U words[lanes]{};
            for (int r=0; r<count; ++r)
                words[r/16] |= U(15*wave[t][(m+4+h+trials[j+r].phase)%67])<<(4*(r%16));
            std::memcpy(&signal[t][h], words, sizeof(V));
        }
        for (int h=0; h<m; ++h) earlier[h] = V{};
        for (int k=1; k<=limit; ++k) {
            for (int h=0; h<2; ++h) cells[m+4+h].value = signal[(k-1)%period][h];
            int width = m+6;
            shrink(cells.data(), width);
            // The detector at fixed site k sees ray k-t at tick t.
            // All rays m and higher carry the wave, which never gives 00000.
            V v = cells[0].value;
            V bits = v | earlier[k%m];
            for (int h=1; h<5; ++h) bits |= cells[h].value;
            V mask = ~(bits | (bits>>1) | (bits>>2)) & (v>>3) & U(0x1111111111111111);
            if (k>=m && !empty_mask(mask)) {
                U words[lanes];
                std::memcpy(words, &mask, sizeof(V));
                for (int r=0; r<count; ++r) if ((words[r/16]>>(4*(r%16)))&1) {
                    auto c = trials[j+r];
                    std::cout << c.phase << ' ' << c.first << ' ' << c.second << ' ' << k << '\n';
                }
            }
            earlier[k%m] = V{};
            for (int h=1; h<m; ++h)
                earlier[(k+h)%m] |= ~(cells[h].value | cells[h+1].value | cells[h+2].value |
                                      cells[h+3].value | cells[h+4].value);
        }
    }
}

void scalar(int m, int t) { search<U>(m,t); }
#ifdef X86_DISPATCH
__attribute__((target("avx512f"))) void a512(int m, int t) { search<V512>(m,t); }
__attribute__((target("avx2"))) void a256(int m, int t) { search<V256>(m,t); }
#else
constexpr auto a512 = scalar;
constexpr auto a256 = scalar;
#endif
}

int main(int argc, char **argv) try {
    if (argc!=4) throw std::invalid_argument("usage: pair_search backend width ticks");
    std::string engine = argv[1];
    auto run = select_backend(engine,scalar,a256,a512);
    int width = std::stoi(argv[2]), ticks = std::stoi(argv[3]);
    if (width<3 || width>64 || ticks<width || ticks>100000000)
        throw std::invalid_argument("need width in 3..64, ticks in width..100000000");
    run(width,ticks);
} catch (const std::exception &ex) {
    std::cerr << ex.what() << '\n';
    return 2;
}
