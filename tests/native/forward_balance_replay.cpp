// Independent replay from raw input rows. Run from the repository root.
// g++ -std=c++17 -O3 -march=native tests/native/forward_balance_replay.cpp -o /tmp/balance
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using W = uint64_t;

int bit(W x, int j) { return (x>>j)&1; }
int triple(W x, int j) { return (x>>j)&7; }
W seed(int y, int q) {
    W v=0x2182f1e713ULL|(W(y)<<30)|(W(q)<<29), x=0;
    for (int j=0; j<38; ++j) x=(x<<1)|bit(v,j);
    return x;
}
W run(W x, int t) {
    while (t-->0) x^=(x<<1)|(x<<2);
    return x;
}
int mode_step(int u, int v) {
    int c=bit(u,3)^(bit(u,1)&bit(v,0))^(bit(u,2)&bit(v,1));
    return v^1^(2*bit(u,0))^(4*c);
}
int mu(int u) { return bit(mode_step(u,mode_step(u,0)),2); }
int gate(int v) { return v^((v&3)==1 ? 4 : 0); }
int balance(int u, int v) {
    if (!mu(u)) return v^1^((v&2) ? 0 : 4);
    int n=bit(v,0)+2*bit(v,2);
    int r=(n+((v&2) ? 1 : 3))%4;
    return (r&1)|(v&2)|((r&2)<<1);
}

struct Dates { int load, write, test, finish; };

// Read the candidate dates only. The rest uses independent forward evolution.
std::vector<Dates> candidates() {
    std::ifstream file("Rule30/ForwardBalanceTableA.lean");
    std::vector<Dates> out;
    std::string line;
    while (std::getline(file,line)) {
        if (line.find("def schedule")!=std::string::npos) break;
        size_t pos=0;
        while ((pos=line.find("⟨",pos))!=std::string::npos) {
            Dates d{};
            if (std::sscanf(line.c_str()+pos,"⟨%d,%d,%d,%d⟩",
                    &d.load,&d.write,&d.test,&d.finish)==4) out.push_back(d);
            ++pos;
        }
    }
    return out;
}

using Row = std::array<W,(12872+4+63)/64>;
void tick(Row &x) {
    W carry=0;
    for (W &w : x) {
        W old=w;
        w^=(old<<1)|(old<<2)|carry;
        carry=(old>>62)|(old>>63);
    }
}
int read(const Row &x, int a) {
    int v=0;
    for (int i=0; i<4; ++i) v|=bit(x[(a+i)/64],(a+i)%64)<<i;
    return v;
}
bool far() {
    auto table=candidates();
    if (table.size()!=512) return false;
    for (auto p : table)
        if (!(0<=p.load && p.load<p.write && p.write<p.test &&
              p.test<p.finish && p.finish<=1539)) return false;
    for (int y=0; y<2; ++y)
    for (int a=12840; a<12872; ++a) {
        int h=(a-39)/2, code=16*((a-38)%2)+h%16;
        uint8_t sample[2][16][1540];
        int incoming[2][16];
        for (int q=0; q<2; ++q) {
            unsigned seen=0;
            for (int v=0; v<16; ++v) {
                Row x{};
                x[0]=seed(y,q);
                for (int i=0; i<4; ++i)
                    if (bit(v,i)) x[(a+i)/64]|=W(1)<<((a+i)%64);
                for (int t=0; t<h; ++t) tick(x);
                int j=read(x,a);
                incoming[q][v]=j;
                if (q && incoming[0][v]!=j) return false;
                seen|=1u<<j;
                for (int t=0; t<=1539; ++t) {
                    sample[q][j][t]=read(x,a);
                    tick(x);
                }
            }
            if (seen!=65535) return false;
        }
        for (int u=0; u<16; ++u) {
            Dates p=table[16*code+u];
            for (int j=0; j<16; ++j) {
                auto x=sample[1][j], z=sample[0][j];
                int l=x[p.load]&7, w=x[p.write]&7, r=x[p.test]&7, d=x[p.finish]&7;
                if (w!=(l^1) || r!=gate(w) || d!=balance(u,l)) return false;
                if (((x[p.test+1]^x[p.test])>>3)!=bool(r&6)) return false;
                if ((z[p.load]&3)!=(l&3) || (z[p.write]&3)!=((l&3)^2)) return false;
                for (int b : {0,8}) {
                    auto next=sample[1][mode_step(u,j&7)|b];
                    if ((next[p.load]&7)!=d) return false;
                }
            }
        }
    }
    return true;
}

struct Short {
    int y, exponent, site, mode, load, write, test, finish, early, bias;
};
constexpr Short examples[]={
    {0, 18, 39, 7, 2, 824, 831, 856, 0, 1},
    {0, 20, 44, 10, 13, 21, 48, 105, 1, 1},
    {0, 21, 46, 10, 194, 1036, 1043, 1054, 0, 1},
    {0, 22, 48, 12, 36, 598, 639, 674, 1, 0},
    {0, 24, 52, 8, 121, 221, 338, 435, 1, 0},
    {1, 18, 39, 14, 338, 348, 491, 538, 1, 1},
    {1, 19, 41, 6, 283, 297, 342, 457, 0, 0},
    {1, 20, 43, 8, 9, 345, 394, 403, 1, 0},
    {1, 22, 47, 8, 49, 243, 254, 269, 1, 0},
    {1, 24, 52, 2, 117, 403, 518, 531, 1, 0},
};

bool short_period(Short s) {
    int a=s.site, h=(a-39)/2, period=1<<s.exponent;
    W low=(W(1)<<a)-1, initial=seed(s.y,1);
    W x1=run(initial,period), x2=run(x1,period);
    if ((x1&low)!=initial || !bit(x1,a)) return false;
    if ((x2&low)!=initial || (triple(x2,a)!=4*mu(s.mode))) return false;
    unsigned seen=0;
    for (int v=0; v<8; ++v) {
        W x=initial|(W(v)<<a);
        int last=-1, early=-1;
        for (int k=0; k<5; ++k) {
            if ((x&low)!=initial) return false;
            int e=triple(run(x,s.early),a)&3;
            int l=triple(run(x,s.load),a);
            if (k && (last!=l || e!=(early^3))) return false;
            early=e;
            seen|=1u<<l;
            if (bit(l,1)!=(bit(e,0)^bit(e,1)^s.bias)) return false;
            W write=run(x,s.write), test=run(x,s.test);
            int w=triple(write,a), r=triple(test,a);
            last=triple(run(x,s.finish),a);
            if (w!=(l^1) || r!=gate(w) || last!=balance(s.mode,l)) return false;
            if (bit(run(test,1)^test,a+3)!=bool(r&6)) return false;
            if ((triple(run(x^256,s.load),a)&3)!=(l&3)) return false;
            if ((triple(run(x^256,s.write),a)&3)!=((l&3)^2)) return false;
            for (int i=0; i<2; ++i) {
                W changed=write^(W(1)<<(a+i));
                if (triple(run(changed,s.test-s.write),a)!=gate(w^(1<<i))) return false;
            }
            W next=run(x,period);
            if (triple(run(next,h),a)!=mode_step(s.mode,triple(run(x,h),a))) return false;
            x=next;
        }
    }
    return seen==255;
}
int main() {
    if (!far()) return 1;
    std::cout<<"512 long schedules, both Y values, 16 raw inputs, both commands passed\n";
    for (auto s : examples) {
        if (!short_period(s)) return 2;
        std::cout<<"Y="<<s.y<<" 2^"<<s.exponent<<" ray "<<s.site
                 <<" mode "<<s.mode<<" carry "<<mu(s.mode)<<" passed\n";
    }
    std::cout<<"10 short stations, 400 direct visits passed\n";
}
