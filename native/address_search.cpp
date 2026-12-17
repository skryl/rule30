// Find all 16 autonomous address functions with selective readback.
#include "program_cycles.hpp"

namespace {
using namespace periods;
struct Program {
    Word word;
    unsigned period, lag, polarity, accumulator;
};
Program programs[16]{};
int found = 0;

// All 32 inputs A, B, S, M1, M0 in parallel, initially R = 0.
// The low eight output lanes have both memory cells zero. Accept R
// only when exactly the previously selected cell is XORed into them.
void reader(Word x, unsigned op, unsigned period) {
    if (programs[op].word) return;
    unsigned a=0xaaaaaaaa, b=0xcccccccc, k=0xffffffff, s=0xf0f0f0f0;
    unsigned one=0xff00ff00, zero=0xffff0000, r=0;
    unsigned lag=0, mask=0;
    const unsigned previous = 0xf0 ^ (op*0x11);
    const unsigned want = ((previous << 8) | ((previous ^ 255) << 16) | 0xff000000);
    Word y=x;
    for (unsigned t=1; t<=period; ++t) {
        r ^= zero | one;
        zero ^= one | s;
        one ^= s | k;
        s ^= k | b;
        k ^= b | a;
        b ^= a | -unsigned(y & 1);
        a ^= -unsigned((y | (y>>1)) & 1);
        y = advance(y);
        if (!lag && t < period && (r ^ (r & 255)*0x01010101u) == want) {
            lag=t;
            mask=r & 255;
        }
    }
    if (lag) {
        programs[op]={x,period,lag,mask,r};
        ++found;
    }
}

void phases(Word x, int exponent, Map map) {
    if (map.a!=0xaaaa || map.b!=0xcccc || map.c!=0xf0f0) return;
    Toggles t(map);
    const unsigned period = 1u << exponent;
    for (unsigned i=0; i<period; ++i) {
        // Fix spacer C=1. D is the selector S, E is M1, Z is M0.
        // The high nibble of each relevant byte corresponds to C=1.
        if ((t.e & 0xf0f0) == 0xf000 && (t.z & 0xf0f0f0f0) == 0x00f000f0)
            reader(x, (t.d>>4)&15, period);
        t.rotate(x,false);
        x=advance(x);
    }
}
}  // namespace

int main() {
    periods::search<13>(38, phases, [](int width) {
        std::cerr << width << " cells, " << found << " programs\n";
        return found == 16;
    });
    if (found != 16) return 1;
    for (int i=0; i<16; ++i) {
        const auto &p=programs[i];
        std::cout << i << ' ' << p.word << ' ' << p.period << ' ' << p.lag << ' '
                  << p.polarity << ' ' << p.accumulator << '\n';
    }
}
