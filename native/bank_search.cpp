// Find a bank whose selective read directly controls two more writes.
#include "program_cycles.hpp"

namespace {
using namespace periods;
bool compact, direct;

// Six free sites in order R Y0 Y1 X0 X1 S from left to right.
// At the start of a round X[S] selects which stored Y value to read.
// It is the destination of the preceding round's Y write.
void readout(Word x) {
    unsigned s=0xaaaaaaaa, x1=0xcccccccc, x0=0xf0f0f0f0;
    unsigned y1=0xff00ff00, y0=0xffff0000, r=0;
    const unsigned old = ((s & x1) | (~s & x0)) & 255;
    const unsigned want = (old<<8) | ((255^old)<<16) | 0xff000000;
    Word head=x;
    unsigned lag=0, mask=0;
    for (unsigned t=1; t<=4096; ++t) {
        r ^= y0 | y1;
        y0 ^= y1 | x0;
        y1 ^= x0 | x1;
        x0 ^= x1 | s;
        x1 ^= s | -unsigned(head & 1);
        s ^= -unsigned((head | (head>>1)) & 1);
        head=advance(head);
        if (t<4096 && (r ^ (r&255)*0x01010101u) == want && (!lag || !(r&255))) {
            lag=t;
            mask=r&255;
        }
    }
    if (lag && (!compact || (!mask && !direct))) {
        compact=true;
        direct |= !mask;
        std::cout << x << " 4096 " << lag << ' ' << mask << ' ' << r << std::endl;
    }
}

void phases(Word x, int exponent, Map map) {
    if (exponent!=12 || map.a!=0x5555 || (map.b!=0x6666 && map.b!=0x9999)) return;
    Toggles t(map);
    for (int i=0; i<4096 && !direct; ++i) {
        // S flips. X[S] flips. H = X[1-S] is the last bit written.
        // H selects Y[H] and preserves the other Y cell.
        if (t.b==0xaaaa && t.c==0x5555 && t.d==0xe4e4 && t.e==0x1b1b)
            readout(x);
        t.rotate(x,true);
        x=advance(x);
    }
}
}  // namespace

int main() {
    periods::search<12>(44, phases, [](int width) {
        std::cerr << width << " program cells\n";
        return direct;
    });
    return direct ? 0 : 1;
}
