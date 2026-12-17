// Literal Rule 30 steps on every ray from zero through the four targets.
// g++ -std=c++17 -O3 -march=native tests/native/forward_reach_replay.cpp -o /tmp/reach
#include <array>
#include <cstdint>
#include <iostream>

struct Plan { int load, write, use, direct, swap; };
constexpr Plan plans[] = {
    {3,391,655,1,0}, {9,491,1311,0,0}, {3,299,1099,1,1},
    {1,700,1654,1,1}, {9,1840,1938,1,0}, {3,213,1567,0,1},
    {9,90,298,1,1}, {3,1578,1624,0,1}, {0,351,997,0,0},
    {2,652,712,1,1}, {23,702,1234,0,0}, {1,441,535,1,1},
    {11,631,879,0,0}, {2,471,1177,1,0}, {8,984,1926,0,1},
    {34,132,1282,0,0}, {0,382,490,0,0}, {72,1123,1565,0,0},
    {2,801,1735,1,1}, {1,28,116,0,0}, {0,599,1423,1,0},
    {0,1717,2129,1,0}, {11,787,2019,0,1}, {1,28,116,1,0},
    {3,1182,1672,1,1}, {39,842,974,1,1}, {12,1461,1649,1,0},
    {1,28,116,0,0}, {7,1071,1447,0,0}, {39,383,1423,0,1},
    {102,549,1475,1,1}, {1,28,116,1,0}
};

constexpr int front = 37, tap = 8, shortest = 12802;
constexpr int max_ray = front+shortest+31+4;
using Tape = std::array<uint64_t, max_ray/64+1>;

inline int get(const Tape &x, int k) {
    return (x[k/64] >> (k%64)) & 1;
}

inline void flip(Tape &x, int k) {
    x[k/64] ^= uint64_t(1) << (k%64);
}

// Carry the old high bits into the next word. No clipping at the marker.
inline void tick(Tape &x) {
    uint64_t carry = 0;
    for (auto &w : x) {
        uint64_t u = w;
        w = u ^ ((u << 1) | (u << 2) | carry);
        carry = (u >> 63) | (u >> 62);
    }
}

void run(Tape &x, int t) {
    while (t-- > 0) tick(x);
}

Tape launch(int y, int q, int d, int state) {
    const uint64_t z = 0x2182f1e713ULL | (uint64_t(y) << 30) | (uint64_t(q) << 29);
    Tape x{};
    for (int i=0; i<=front; ++i)
        if ((z >> i) & 1) flip(x, front-i);
    flip(x, d);
    for (int i=0; i<4; ++i)
        if ((state >> i) & 1) flip(x, d+1+i);
    return x;
}

struct Site {
    int a, b, c, d;
    int first(const Tape &x) const { return get(x,a) | (get(x,b) << 1); }
    int second(const Tape &x) const { return get(x,c) | (get(x,d) << 1); }
};

struct Observation {
    int load, write, before, after;
};

bool replay(int y, int q, int distance, int raw, Observation &out) {
    int d = front+distance, t = (distance-1)/2;
    const Plan &p = plans[16*(distance%2)+t%16];
    Site j{d+2-p.direct, d+1+p.direct, d+3+p.swap, d+4-p.swap};
    Tape x = launch(y,q,d,raw);
    if (get(x,tap)!=q || get(x,7)!=y) return false;
    // Check one complete 64-tick controller cycle, including its last write.
    run(x,56);
    if (get(x,7)!=y || get(x,tap)==q || get(x,6) || !get(x,5)) return false;
    run(x,2);
    if (get(x,6)) return false;
    run(x,6);
    if (get(x,7)!=y || get(x,tap)!=q) return false;
    run(x,t+p.load-64);
    out.load = j.first(x);
    run(x,p.write-p.load);
    out.write = j.first(x);
    out.before = j.second(x);
    if ((out.write ^ out.load) != (q ? 1 : 2)) return false;
    const int selected = q ? j.a : j.b;
    const int other = q ? j.b : j.a;
    const int expected = out.before ^ (get(x,selected) ? 1 : 2);
    Tape changed = x, untouched = x;
    flip(changed, selected);
    flip(untouched, other);
    run(x,p.use-p.write);
    run(changed,p.use-p.write);
    run(untouched,p.use-p.write);
    out.after = j.second(x);
    return out.after==expected && j.second(changed)==(expected^3)
           && j.second(untouched)==expected;
}

int main() {
    unsigned count = 0;
    for (int extra=0; extra<32; ++extra)
    for (int y=0; y<2; ++y) {
        unsigned seen[2]{};
        for (int raw=0; raw<16; ++raw) {
            Observation o[2]{};
            for (int q=0; q<2; ++q) {
                if (!replay(y,q,shortest+extra,raw,o[q])) {
                    std::cerr << "failure at " << extra << " " << y << " "
                              << raw << " " << q << "\n";
                    return 1;
                }
                seen[q] |= 1u << (o[q].load + 4*o[q].before);
                ++count;
            }
            // The two actual runs differ initially only at ray 8.
            if (o[0].load!=o[1].load || (o[0].write ^ o[1].write)!=3) return 2;
        }
        if (seen[0]!=65535 || seen[1]!=65535) return 3;
    }
    std::cout << count << " direct passages, " << count/2
              << " command comparisons, " << 2*count
              << " written-site comparisons passed\n";
}
