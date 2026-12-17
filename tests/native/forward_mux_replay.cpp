// Independent replay from the unshifted seed. Compile with
// g++ -std=c++17 -O3 -march=native tests/native/forward_mux_replay.cpp -o /tmp/mux
#include <cstdint>
#include <iostream>

using U = std::uint64_t;
U one(int i) { return U(1) << i; }
int bit(U x, int i) { return int((x >> i) & 1); }
U run(U x, int ticks) {
    while (ticks--) x ^= (x << 1) | (x << 2);
    return x;
}

constexpr int times[] = {1588,11348,23376,30640,34356};
constexpr int waits[4][4] = {{314,48,310,200},{6,312,4,296},
                            {40,104,16,218},{4,60,364,62}};

bool records() {
    const U mask = one(49)|one(50)|one(51)|one(53);
    int checks = 0, swings = 0;
    for (int start = 0; start < 4; ++start) {
        for (int i = 0; i < 32; ++i) {
            U x = (run(6953,times[start]) & (one(49)-1)) | (U(i) << 49);
            U init = x;
            for (int k = 0; k < 16; ++k) {
                int p = (start+k)%4;
                if (p != 1-bit(x,46)+2*bit(x,47)) return false;
                int l = bit(x,49), r = bit(x,50), z = bit(x,51);
                int gap = waits[p][l+2*r], dt = times[p+1]-times[p];
                U y = run(x,gap);
                if ((x^y) & mask) return false;
                U next = run(y,dt-gap);
                U delta = one(p == 3 ? 49 : 50);
                switch (p) {
                    case 0: if (l) delta |= one(51); else if (z) delta |= one(53); break;
                    case 1: delta |= one(r ? 51 : 53); break;
                    case 2: delta |= one(l != r ? 51 : 53); break;
                    case 3: if (l) delta |= one(51); else if (!r) delta |= one(53); break;
                }
                if (((x^next)&mask) != delta) return false;
                U edit = run(x^one(p ? 50 : 49),dt);
                if ((p == 1 || p == 2) && (!bit(edit^next,51) || !bit(edit^next,53)))
                    return false;
                if (p == 3 && bit(edit^next,53) != 1-l) return false;
                if (p == 0 && !bit(edit^next,51)) return false;
                ++checks;
                swings += bit(delta,51)+bit(delta,53);
                x = next;
            }
            if (((x^init)&(one(54)-1)) != one(53)) return false;
        }
    }
    std::cout << checks << " writes with reload and fresh-bit comparison; "
              << swings << " active second writes\n";
    return true;
}

bool mux() {
    U stem = run(6953,4448) & (one(49)-1);
    int checks = 0;
    for (int i = 0; i < 32; ++i) {
        U x = stem | (U(i) << 49);
        for (int k = 0; k < 8; ++k) {
            U y = run(x,32768);
            if ((y&(one(49)-1)) != stem) return false;
            int a = bit(x,49), b = bit(x,50), z = bit(x,51);
            if (bit(y^x,53) != (b ? z : !a)) return false;
            int changes[] = {!b, a == z, b};
            for (int j = 0; j < 3; ++j)
                if (bit(run(x^one(49+j),32768)^y,53) != changes[j]) return false;
            ++checks;
            x = y;
        }
    }
    std::cout << checks << " mux updates and " << 3*checks << " input comparisons\n";
    return true;
}
int main() { return records() && mux() ? 0 : 1; }
