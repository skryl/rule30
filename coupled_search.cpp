// Search all 4,096 autonomous coupled register commands.
#include "program_cycles.hpp"

namespace {
using namespace periods;
constexpr int max_exponent = 10;
Word result[4096]{};
int found = 0;

void phases(Word x, int exponent, Map m) {
    if (exponent != max_exponent) return;
    if (m.a != 0x5555 || (m.b != 0x6666 && m.b != 0x9999)) return;
    Toggles t(m);
    for (int i=0; i<(1<<exponent); ++i) {
        if (t.b==0x5555 && t.c==0) {
            for (unsigned c0=0; c0<2; ++c0) {
                if ((t.e>>(4*c0))&0x0f0f) continue;
                for (unsigned e0=0; e0<2; ++e0) {
                    unsigned z=t.z>>(4*c0+16*e0);
                    unsigned id=((t.d>>(4*c0))&15) | ((z&15)<<4) | (z&0xf00);
                    if (!result[id]) {
                        result[id]=(x<<2) | (e0<<1) | c0;
                        ++found;
                    }
                }
            }
        }
        t.rotate(x,true);
        x = advance(x);
    }
}
}  // namespace

int main() {
    periods::search<max_exponent>(36, phases, [](int width) {
        std::cerr << width << " cells, " << found << " programs\n";
        return found == 4096;
    });
    if (found != 4096) return 1;
    for (int i=0; i<4096; ++i) std::cout << i << ' ' << result[i] << '\n';
}
