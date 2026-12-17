// Independent ordinary forward replay. Rays increase toward the left.
// g++ -O3 -std=c++17 tests/native/forward_wall_replay.cpp -o /tmp/fw
#include <cstdint>
#include <iostream>
#include <string_view>

using W = __uint128_t;
constexpr int bit(W x, int j) { return int(x >> j & 1); }
constexpr int word(W x, int j) { return int(x >> (j+1) & 511); }
constexpr W tick(W x) { return x ^ ((x << 1) | (x << 2)); }
W run(W x, unsigned n) {
    while (n--) x = tick(x);
    return x;
}

bool ready(W x, int j) {
    return !bit(x,j) && !bit(x,j+1) && !bit(x,j+3)
           && bit(x,j+2) != bit(x,j+4);
}

// Each call starts from the actual row. Compare only the two physical
// records and the selected scratch site, without evaluating the other gates.
bool write_read(W x, int j, unsigned gap) {
    if (!ready(x,j)) return false;
    int mode = bit(x,j+4), hand = bit(x,j+5), a = mode ^ hand;
    W p = run(x, 8), q = run(p,gap);
    if (!ready(q,j) || word(p,j) != word(q,j)) return false;
    if (bit(run(x,2),j+5) == a || bit(p,j+5) == hand) return false;
    int records = int((p ^ x) >> (j+6) & 3);
    if (records != (1 << a)) return false;
    int port = j+8+(mode & !hand);
    int mask = mode ? 1 : (!hand ^ bit(p,j+6+(1-a)));
    W altered = run(p ^ (W(1) << (j+6+a)), gap);
    if ((word(q,j) ^ word(altered,j)) != (1 << (5+a))) return false;
    int response = bit(run(q,4),port);
    return response == (bit(p,port) ^ bit(p,j+6+a) ^ mask)
           && response != bit(run(altered,4),port);
}

bool local() {
    for (int w=0; w<512; ++w) {
        W x = 1 + 2*(w&1) + 4*w;
        if (word(run(x,64),1) != w) return false;
        unsigned n = 0;
        while (n<8 && !ready(x,1)) { x = tick(x); ++n; }
        if (n==8 || !write_read(x,1,0)) return false;
    }
    for (int mode=0; mode<2; ++mode)
    for (int hand=0; hand<2; ++hand)
    for (int data=0; data<16; ++data) {
        W x = 1 | ((!mode) << 3) | (mode << 5) | (hand << 6) | (data << 7);
        W a = run(x,8), b = run(x,16);
        if (!hand) {
            int mask = int((x^b) >> 9 & 3);
            if (mode) {
                if (mask != 2*(bit(x,7)==bit(a,8))) return false;
            } else if (mask != (bit(a,7) ? 1 : 2)) return false;
        }
        if (((run(x ^ 64,8)^a) >> 7 & 3) != 3) return false;
        if (((run(run(x,2) ^ 64,6)^a) >> 7 & 3) != (mode ? 1 : 2)) return false;
        // The root has a permanent driving pair. A 4096-tick jump
        // suffices for its eleven rays. Include two complete wraps.
        W y=x;
        for (int step=0; step<16; ++step) {
            unsigned gap = (step%8==7 ? 4096-64 : 4096);
            if (!write_read(y,1,gap)) return false;
            y = run(y,8+gap);
            if (word(y,1) != word(run(x,8*(step+1)),1)) return false;
        }
    }
    return true;
}

bool direct() {
    W x=1;
    unsigned t=0;
    for (int k=16; k<=28; ++k) {
        unsigned target=1u<<k;
        x=run(x,target-t);
        t=target;
        int d=1;
        while (d<128 && !bit(x,d)) ++d;
        int j=d+1;
        while (j<127 && bit(x,j)!=bit(x,j+1)) ++j;
        if (j+9>=128) return false;
        W y=x;
        int wait=0;
        while (wait<8 && !ready(y,j)) { y=tick(y); ++wait; }
        if (wait==8 || 2*(wait+12)>=d || !write_read(y,j,0)) return false;
        std::cout << "2^" << k << " source " << d << " pair " << j
                  << " delay " << wait << " word " << word(y,j) << '\n';
    }
    return true;
}

int main(int argc, char** argv) {
    if (!local()) return 1;
    std::cout << "512 raw words, 64 ready states, 1024 visits with edits passed\n";
    if (argc>1 && std::string_view(argv[1])=="--direct" && !direct()) return 2;
}
