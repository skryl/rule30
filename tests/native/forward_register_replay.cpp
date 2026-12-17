// Independent finite checks. Compile with
// g++ -std=c++17 -O3 -march=native tests/native/forward_register_replay.cpp -o /tmp/register
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
constexpr U seed = 6953;
constexpr int gap = 16;
int bit(U x, int j) { return int((x >> j) & 1); }
U one(int j) { return U(1) << j; }
U step(U x) { return x ^ ((x << 1) | (x << 2)); }
U run(U x, int t) {
    while (t--) x = step(x);
    return x;
}
int low(U x) { return x ? __builtin_ctzll(x) : 64; }

bool ports() {
    // Each code consists of one initial enable bit and four port quadruples.
    std::vector<bool> seen(1 << 17);
    for (U data = 0; data < seen.size(); ++data) {
        U x = (data << 4) | 11;
        U code = data & 1;
        for (int i = 0; i < 4; ++i) {
            int u = 4 + 4*i;
            int a = bit(x,u+1), b = bit(x,u+2), c = bit(x,u+3), d = bit(x,u+4);
            int side = b ^ c;
            int fire = bit(x,u) | a;
            int in[] = {d, d ^ b};
            code |= U(a | (side << 1) | (in[0] << 2) | (in[1] << 3)) << (1+4*i);
            x = step(x);
            int b1 = bit(x,u+2);
            x = step(x);
            int d2 = bit(x,u+4);
            int out[] = {d2, d2 ^ b1};
            if ((out[side] ^ in[side]) != fire || out[1-side] != in[1-side]) return false;
        }
        if (seen[code]) return false;
        seen[code] = true;
    }
    std::cout << seen.size() << " distinct four-port programs\n";
    return true;
}

struct Board {
    int p, width, first, second, u, tick, truth;
    U mask() const {
        return one(first) | one(second) | ((one(width)-1) << u);
    }
    int inputs(U x) const { return bit(x,first) | (bit(x,second) << 1); }

    bool check() const {
        if (low(run(seed,p)^seed) != first || low(run(seed,2*p)^seed) != second ||
                low(run(seed,4*p)^seed) != u) return false;
        U z = seed;
        int table = 0, raw = 0, pairs = 0;
        for (int i = 0; i < 8; ++i) {
            U y = run(z,gap), next = run(y,p-gap);
            int v = inputs(y);
            pairs |= 1 << (v + 4*bit(y,u));
            if (((z^y) & mask()) || bit(next^y,u) != bit(truth,v)) return false;
            table |= bit(next^y,u) << v;
            raw |= int(bool((run(y,tick) >> (u-2)) & 3)) << v;
            if (i < 4) {
                std::array<U,32> out{};
                for (int w = 0; w < (1 << width); ++w) {
                    U a = (y & (one(u)-1)) | (U(w) << u);
                    U b = run(a,p-gap);
                    if (bit(b^a,u) != bit(truth,v) || ((b^run(b,gap)) & mask())) return false;
                    if ((b^next) & (one(u)-1)) return false;
                    out[w] = (b >> u) & (one(width)-1);
                    for (int j = 0; j < w; ++j)
                        if (low(out[w]^out[j]) != low(w^j)) return false;
                    U c = (z & (one(u)-1)) | (U(w) << u);
                    if ((run(c,gap)^c) & mask()) return false;
                    for (int j = 0; j < width-2; ++j) {
                        U flip = c ^ one(u+j);
                        if (((run(flip,gap)^c) & mask()) != one(u+j)) return false;
                    }
                }
            }
            z = next;
        }
        std::cout << p << " ticks, " << (4 << width) << " phase-payload settings\n";
        return pairs == 255 && table == truth && raw == 14;
    }
};

bool joined(const Board& a, const Board& b) {
    U m = seed;
    std::vector<U> states(4*73+1);
    for (U &z : states) {
        z = m;
        m = run(m,a.p);
    }
    for (int r = 0; r < 4; ++r) {
        int delay = 4+bit(states[r]^seed,a.u);
        for (int k = 0; k < 64; ++k) {
            int j = r+4*(k+delay), l = k+8;
            int dt = b.p*l+gap-a.p*j;
            U x = states[j], y = run(states[l*4],gap);
            if (dt <= gap+b.p || bit(x^y,a.u) || !bit(run(x^one(a.u),dt)^y,a.u))
                return false;
        }
    }
    std::cout << "256 handoffs and one-site comparisons\n";
    return true;
}

int main() {
    Board a{8192,5,46,47,49,0,8}, b{32768,3,49,51,53,2,1};
    return ports() && a.check() && b.check() && joined(a,b) ? 0 : 1;
}
