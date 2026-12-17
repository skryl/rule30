// Full returns on the two short examples, with no phase-table import.
// g++ -std=c++17 -O3 -march=native tests/native/forward_routes_replay.cpp -o /tmp/routes
#include <cstdint>
#include <iostream>
#include <stdexcept>

using W = std::uint64_t;
constexpr int period = 262144;
int bit(W v, int i) { return (v >> i) & 1; }
int read(W x) { return (x >> 39) & 15; }
W run(W x, int t) {
    while (t-- > 0) x ^= (x << 1) | (x << 2);
    return x;
}
void require(bool ok) {
    if (!ok) throw std::runtime_error("Route replay failed");
}

struct Phase { int use,correct,end,mode; };
struct Schedule { int load,route; Phase a[2]; };
const Schedule table[2] = {
    {145,265,{{327,635,925,24},{369,577,985,28}}},
    {52,224,{{252,320,602,23},{320,476,548,31}}}
};

W seed(int y) {
    W v=0x2182f1e713ULL | W(y)<<30 | W(1)<<29, x=0;
    for (int i=0;i<38;i++) x=(x<<1) | bit(v,i);
    return x;
}

void trace(int y, int i) {
    const auto &s=table[y];
    W x=seed(y)|(W(i)<<39);
    int expected=read(run(x,s.load)), first=expected;
    for (int k=0;k<8;k++) {
        int v=read(run(x,s.load));
        require(v==expected);
        auto p=s.a[v&1];
        W w=run(x,s.route);
        int r=read(w), q=bit(v,1)^y;
        require(r==(v^1^(q ? 4 : 8)));
        require(bit(w^run(w,1),43)==bool(r&12));
        int u=read(run(x,p.use)), m=read(run(x,p.correct));
        require(u==(r^((bit(r,2)^y)<<3)));
        require(read(run(w^(W(1)<<41),p.use-s.route))==(u^12));
        int b=bit(v,1), c=bit(v,2);
        int dc=bit(p.mode,0)^(bit(p.mode,1)&b);
        int dd=bit(p.mode,2)^(bit(p.mode,3)&b)^(bit(p.mode,4)&c);
        W z=run(x,p.end);
        expected=v^3^(dc<<2)^(dd<<3);
        require(read(z)==expected && m==((u&11)|(expected&4)));
        W changed=run(z^(W(1)<<40),period-p.end+s.load);
        require(read(changed)==(expected^2));
        require(read(run(changed,s.route-s.load))==((expected^2)^1^((q) ? 4 : 8)));
        x=run(z,period-p.end);
    }
    require(expected==first && read(run(x,s.load))==first);
}

int main() {
    for (int y=0;y<2;y++)
        for (int i=0;i<32;i++) trace(y,i);
    std::cout<<"512 complete returns and 1024 raw edits passed\n";
}
