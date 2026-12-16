// Find the least certified phase in a closed 128-ray singleton window.
// The starting high is bit 0, deeper western sites have larger indices.
// Full-row appointment replays use orbit_fast independently.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using U = std::uint64_t;
using Word = __uint128_t;

inline Word next(Word row) { return row ^ ((row << 1) | (row << 2)); }
Word advance(Word row, U ticks) {
    for (U t=0;t<ticks;++t) row=next(row);
    return row;
}

int first(Word bits) {
    if (!bits) throw std::runtime_error("first difference outside the 128-ray band");
    return U(bits) ? __builtin_ctzll(U(bits)) : 64+__builtin_ctzll(U(bits >> 64));
}

int triple(Word row,int d) {
    return int((row >> (d-2)) & 7);
}

void station(int i) {
    U F = U(1) << (3*i);
    Word a=1, b=advance(a,F), c=advance(b,F);
    int d=first(a^c);
    if (d<2) throw std::runtime_error("missing eastern cells");
    for (U phase=0;phase<4*F;++phase) {
        int one=triple(a,d), empty=triple(b,d), zero=triple(c,d);
        if (!one && (empty&3)) {
            if (zero!=4) throw std::runtime_error("antiperiod violated");
            std::cout<<i<<" "<<F<<" "<<d<<" "<<phase<<" "<<one<<" "<<zero<<" "<<empty<<std::endl;
            return;
        }
        a=next(a); b=next(b); c=next(c);
    }
    throw std::runtime_error("bounded phase search exhausted");
}
}

int main(int argc,char **argv) try {
    if (argc!=3) throw std::invalid_argument("usage: stencil first-index last-index");
    int lo=std::stoi(argv[1]), hi=std::stoi(argv[2]);
    if (lo<0 || lo>hi || hi>20) throw std::invalid_argument("need 0 <= first <= last <= 20");
    for (int i=lo;i<=hi;++i) station(i);
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
