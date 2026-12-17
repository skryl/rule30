// Independent full-prefix forward replay, with no inverse or long-clock jump.
// g++ -std=c++17 -O3 -march=native tests/native/forward_carry_replay.cpp -o /tmp/carry
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using W = uint64_t;
W seed(int y, int q=1) {
    W a=0x2182f1e713ULL | (W(y)<<30) | (W(q)<<29);
    W x=0;
    for (int i=0; i<38; ++i) x=(x<<1) | ((a>>i)&1);
    return x;
}
int bit(W x, int j) { return (x >> j)&1; }
int word(W x, int j) { return (x >> j)&15; }
W tick(W x) { return x ^ ((x<<1) | (x<<2)); }
W run(W x, int t) {
    while (t-->0) x=tick(x);
    return x;
}

struct Plan { int write, use, swap; };
const Plan far[] = {
    {209,555,0}, {377,703,1}, {195,827,1}, {549,897,1},
    {155,471,0}, {457,1329,0}, {144,702,0}, {968,1040,0},
    {217,315,1}, {40,794,0}, {277,339,1}, {159,367,1},
    {155,229,0}, {811,1077,0}, {251,397,0}, {225,459,1},
    {61,409,0}, {259,455,1}, {1279,1675,0}, {480,712,0},
    {943,1363,0}, {26,698,0}, {566,1292,0}, {675,753,1},
    {218,244,0}, {292,1112,0}, {110,590,1}, {598,760,1},
    {359,439,0}, {26,380,1}, {857,1257,0}, {869,1105,1}
};

constexpr int width = 12840+32+4;
using Row = std::array<W, (width+63)/64>;
void forward(Row &x, int ticks) {
    while (ticks-->0) {
        W carry=0;
        for (auto &w : x) {
            const W old=w;
            w^=(old<<1) | (old<<2) | carry;
            carry=(old>>62) | (old>>63);
        }
    }
}
int read(const Row &x, int j) {
    int out=0;
    for (int i=0; i<4; ++i) out|=bit(x[(j+i)/64],(j+i)%64)<<i;
    return out;
}
int relay(int v, int swap) {
    return v ^ ((v&1)^swap ? 4 : 8);
}
bool large() {
    for (int y=0; y<2; ++y)
    for (int a=12840; a<12872; ++a) {
        int t=(a-39)/2;
        auto p=far[16*((a-38)%2)+t%16];
        for (int v=0; v<16; ++v) {
            int loaded[2];
            for (int q=0; q<2; ++q) {
                Row x{};
                x[0]=seed(y,q);
                for (int i=0; i<4; ++i)
                    if (bit(v,i)) x[(a+i)/64] |= W(1)<<((a+i)%64);
                forward(x,t);
                loaded[q]=read(x,a);
                if ((loaded[q]&1)!=(v&1)) return false;
                forward(x,p.write);
                int w=read(x,a);
                if (((w^loaded[q])&3)!=(q ? 1 : 2)) return false;
                if (q) {
                    forward(x,p.use-p.write);
                    if (read(x,a)!=relay(w,p.swap)) return false;
                }
            }
            if (loaded[0]!=loaded[1]) return false;
        }
    }
    return true;
}

// A separate finite search for distances much shorter than the theorem's.
// Keep all sixteen physical settings of the four records independent.
Plan short_plan(int y, int a) {
    const int load=(a-39)/2;
    W x[2][16];
    int base[16]{};
    std::vector<int> match[16];
    for (int q=0; q<2; ++q)
    for (int v=0; v<16; ++v) x[q][v]=seed(y,q)|(W(v)<<a);
    for (int t=0; t<4096; ++t) {
        if (t==load)
            for (int v=0; v<16; ++v) base[v]=word(x[1][v],a);
        if (t>load) {
            // Look up candidates by the output for input zero, then
            // check all sixteen inputs before accepting a hit.
            for (int j : match[word(x[1][0],a)]) {
                bool ok[2]={true,true};
                for (int v=0; v<16; ++v) {
                    int r=word(run(seed(y)|(W(v)<<a),j),a);
                    int s=word(x[1][v],a);
                    for (int b=0; b<2; ++b) if (relay(r,b)!=s) ok[b]=false;
                }
                for (int b=0; b<2; ++b) if (ok[b]) return {j,t,b};
            }
            bool ok=true;
            for (int q=0; q<2; ++q)
            for (int v=0; v<16; ++v)
                if (((base[v]^word(x[q][v],a))&3)!=(q ? 1 : 2)) ok=false;
            if (ok) {
                int first=word(x[1][0],a);
                for (int b=0; b<2; ++b) match[relay(first,b)].push_back(t);
            }
        }
        for (auto &w : x) for (auto &z : w) z=tick(z);
    }
    return {0,0,0};
}

bool small(int y) {
    constexpr int levels=7;
    W initial=seed(y);
    int station[levels+1];
    Plan plan[levels];
    W x=initial;
    int time=0;
    for (int i=0; i<=levels; ++i) {
        int p=1<<(18+i);
        x=run(x,p-time);
        time=p;
        if (x==initial) return false;
        int a=__builtin_ctzll(x^initial);
        if (a<39 || a>60 || (i && a<=station[i-1])) return false;
        station[i]=a;
    }
    for (int i=0; i<levels; ++i) {
        int a=station[i], high=station[i+1], p=1<<(18+i), load=(a-39)/2;
        W low=(W(1)<<a)-1;
        auto s=plan[i]=short_plan(y,a);
        if (!s.write || s.use>=p) return false;
        W base=run(initial,s.write)&low;
        unsigned seen=0;
        for (int v=0; v<16; ++v) {
            W w=base|(W(v)<<a);
            W next=run(w,p);
            W use=run(w,s.use-s.write);
            if ((next&low)!=base || bit(next,a)==(v&1)) return false;
            if (word(use,a)!=relay(v,s.swap)) return false;
            seen|=1u<<word(next,a);
        }
        if (seen!=65535) return false;
        int mask=-1, last=-1;
        x=initial;
        for (int k=0; k<8; ++k) {
            if ((x&low)!=initial) return false;
            int r=word(run(x,load),a);
            W written=run(x,s.write);
            int v=word(written,a);
            int u=word(run(written,s.use-s.write),a);
            if ((r&1)!=(k&1) || (k && last!=(r&1)) || ((v^r)&3)!=1) return false;
            if (u!=relay(v,s.swap)) return false;
            int off=word(run(x^256,s.write),a);
            if (((off^v)&3)!=3) return false;
            W next=run(x,p);
            int carry=bit(written^run(next,s.write),high)^(v&1);
            if (k && mask!=carry) return false;
            mask=carry;
            last=v&1;
            x=next;
        }
        std::cout << "Y=" << y << " 2^" << 18+i << " rays " << a << " " << high
                  << " write " << s.write << " relay " << s.use << " mask " << mask << "\n";
    }
    x=initial;
    for (int count=0; count<128; ++count) {
        int expected=count ? __builtin_ctz(count) : levels;
        int at=0;
        while (at<levels) {
            auto s=plan[at];
            W w=run(x,s.write);
            W u=run(w,s.use-s.write);
            if (bit(w^u,station[at]+3-s.swap)) break;
            ++at;
        }
        if (at!=expected) return false;
        x=run(x,1<<18);
    }
    return true;
}

int main() {
    if (!large()) return 1;
    std::cout << "2048 long-distance direct writes passed\n";
    if (!small(0) || !small(1)) return 2;
    std::cout << "14 short stations, 224 return states, 112 visits, 256 count inputs passed\n";
}
