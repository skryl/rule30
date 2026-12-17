// Independent replay in forward ray coordinates. Run from the repository root.
// g++ -std=c++17 -O3 -march=native tests/native/forward_switch_replay.cpp -o /tmp/switch
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using W = uint64_t;
int bit(W x, int j) { return (x>>j)&1; }
W seed(int y) {
    W v=0x2182f1e713ULL|(W(y)<<30)|(W(1)<<29), x=0;
    for (int j=0; j<38; ++j) x=(x<<1)|bit(v,j);
    return x;
}
W tick(W x) { return x^((x<<1)|(x<<2)); }
W run(W x, int n) {
    while (n-->0) x=tick(x);
    return x;
}
int contact(int u, int v) {
    int t=bit(u,3)^(bit(u,1)&bit(v,0))^(bit(u,2)&bit(v,1));
    return (v&7)^1^(2*bit(u,0))^(4*t);
}

struct Plan {
    int load,write,route,reload,second,test;
    int first_sign,swap,next_sign,second_sign,test_sign;
    int finish,slope,bias,source,target,echo_swap,echo_sign;
};
using Trace = std::array<uint8_t,4098>;
struct Report { int loaded,finished,chosen,echo,targets; };

bool check(const Trace &x, const Plan &p, int u, Report &out) {
    int l=x[p.load], w=x[p.write], r=x[p.route], m=x[p.reload];
    int s=x[p.second], t=x[p.test], f=x[p.finish];
    int a=bit(l,0), b=bit(l,1);
    if ((bit(w,0)^p.first_sign)!=a || ((l^w)&6)!=(a ? 2 : 4)) return false;
    int chosen=bit(w,a ? 1 : 2)^p.swap;
    if (((w^r)&24)!=(chosen ? 8 : 16)) return false;
    if (bit(r^x[p.route+1],5)!=bool(r&24)) return false;
    if ((bit(m,0)^p.next_sign)==a || ((m^w)&6)) return false;
    if ((bit(s,0)^p.second_sign)==a || ((s^m)&6)!=(a ? 4 : 2)) return false;
    if (((s^t)&3) || bit(s^t,3)!=(bit(s,a ? 2 : 1)^p.test_sign)) return false;
    int mu=bit(contact(u,contact(u,0)),2);
    int mask=p.bias^(p.slope&b)^((p.slope^mu)&a);
    if (((f^l)&7)!=(3^(4*mask)) || bit(s^f,1)) return false;
    int high=x[p.source], low=x[p.target];
    int echo=bit(high,1)^p.echo_swap;
    if ((bit(high,1)^p.echo_sign)!=b || ((high^low)&24)!=(echo ? 8 : 16)) return false;
    out={l&7,f&7,chosen,echo,(w>>3)&3};
    return true;
}

// Parse just the numerical witness data in the two proof tables.
std::vector<std::vector<int>> table(const std::string &path, int count) {
    std::ifstream file(path);
    std::vector<std::vector<int>> out;
    std::string line,next;
    while (std::getline(file,line)) {
        size_t pos=line.find(" => ⟨");
        if (pos==std::string::npos) continue;
        if (count==35) {
            if (!std::getline(file,next)) return {};
            line+=next;
        }
        std::vector<int> values;
        while (pos<line.size()) {
            if (line.compare(pos,4,"true")==0) {
                values.push_back(1);
                pos+=4;
            } else if (line.compare(pos,5,"false")==0) {
                values.push_back(0);
                pos+=5;
            } else if (line[pos]>='0' && line[pos]<='9') {
                int v=0;
                while (pos<line.size() && line[pos]>='0' && line[pos]<='9')
                    v=10*v+line[pos++]-'0';
                values.push_back(v);
            } else ++pos;
        }
        if (int(values.size())!=count) return {};
        out.push_back(values);
    }
    return out;
}
using Row = std::array<W,(12872+6+63)/64>;
void advance(Row &x) {
    W carry=0;
    for (W &w : x) {
        W old=w;
        w^=(old<<1)|(old<<2)|carry;
        carry=(old>>62)|(old>>63);
    }
}
int read(const Row &x, int a) {
    int result=0;
    for (int i=0; i<6; ++i) result|=bit(x[(a+i)/64],(a+i)%64)<<i;
    return result;
}

bool far() {
    auto main=table("Rule30/ForwardSwitchPlans.lean",35);
    auto echo=table("Rule30/ForwardSwitchEchoA.lean",4);
    if (main.size()!=64 || echo.size()!=64) return false;
    for (int y=0; y<2; ++y)
    for (int a=12840; a<12872; ++a) {
        int h=(a-39)/2, code=16*((a-38)%2)+h%16;
        std::array<Trace,32> sample{};
        uint32_t seen=0;
        for (int v=0; v<32; ++v) {
            Row x{};
            x[0]=seed(y);
            for (int j=0; j<5; ++j)
                if (bit(v,j)) x[(a+j)/64]|=W(1)<<((a+j)%64);
            for (int t=0; t<h; ++t) advance(x);
            int i=read(x,a)&31;
            seen|=1u<<i;
            for (int t=0; t<=2128; ++t) {
                sample[i][t]=read(x,a);
                advance(x);
            }
        }
        if (seen!=0xffffffffu) return false;
        for (int u=0; u<16; ++u) {
            int idx=2*code+(u&1), end=11+3*(u/2);
            const auto &m=main[idx], &e=echo[idx];
            Plan p={m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[8],m[9],m[10],
                    m[end],m[end+1],m[end+2],e[0],e[1],e[2],e[3]};
            if (!(p.load<p.write && p.write<p.route && p.route<p.reload &&
                  p.reload<p.second && p.second<p.test && p.test<p.finish &&
                  p.finish<=2099 && p.source<p.target && p.target<=2128)) return false;
            for (int i=0; i<32; ++i) {
                Report out;
                if (!check(sample[i],p,u,out)) return false;
                for (int j=0; j<4; ++j) {
                    const auto &next=sample[contact(u,i)|(j<<3)];
                    if ((next[p.load]&7)!=out.finished) return false;
                    if (bit(next[p.source],1)==bit(sample[i][p.source],1)) return false;
                }
            }
        }
    }
    return true;
}

// Smaller exponents have their own search dates. All dates here are
// relative to the contact row, so periods can be replayed in full.
struct Short { int y,exponent,site,mode; Plan p; };
const Short cases[]={
    {0,18,39,7,{140,1290,1398,1564,1708,1754,0,1,0,0,1,1808,1,0,728,996,0,0}},
    {0,20,44,10,{271,615,843,853,903,925,0,0,1,1,1,1015,1,1,1177,1761,1,0}},
    {0,21,46,10,{34,118,782,830,876,1056,0,1,1,1,0,1240,0,0,170,1318,0,0}},
    {0,22,48,12,{14,336,1240,1278,1320,1432,0,1,1,0,1,1558,1,1,282,474,0,0}},
    {0,24,52,8,{100,558,1354,1424,1566,1622,0,0,1,0,0,1758,0,0,1104,2064,1,0}},
    {1,18,39,14,{158,1364,1484,1596,1696,1718,0,1,1,0,0,1742,1,0,389,629,1,0}},
    {1,19,41,6,{93,281,593,651,775,857,0,1,0,1,0,885,0,1,1698,1850,1,0}},
    {1,20,43,8,{71,333,433,485,663,745,1,0,0,0,0,951,1,0,677,2069,0,0}},
    {1,22,47,8,{44,216,1132,1168,1244,1304,1,1,0,0,0,1382,0,0,1483,2387,1,0}},
    {1,24,52,2,{40,332,588,626,640,872,1,1,1,1,0,876,0,1,261,717,1,0}},
};

bool full(Short s) {
    int a=s.site, h=(a-39)/2, period=1<<s.exponent;
    W initial=seed(s.y), low=(W(1)<<a)-1;
    W base=run(initial,h)&low;
    if ((run(initial,period) & ((W(1)<<(a+1))-1))!=(initial|(W(1)<<a))) return false;
    std::array<W,32> words{};
    std::array<Report,32> first{},last{};
    uint32_t seen=0, requests=0;
    for (int i=0; i<32; ++i) words[i]=run(initial|(W(i)<<a),h);
    for (int k=0; k<5; ++k) {
        for (int i=0; i<32; ++i) {
            W x=words[i];
            if ((x&low)!=base) return false;
            Trace tr{};
            for (int t=0; t<=4096; ++t) {
                tr[t]=(x>>a)&63;
                x=tick(x);
            }
            Report v;
            if (!check(tr,s.p,s.mode,v)) return false;
            if (k==0) {
                first[i]=v;
                seen|=1u<<(v.loaded+8*v.targets);
            } else {
                if (v.loaded!=last[i].finished || v.echo==last[i].echo) return false;
                if (k==1) requests|=1u<<(first[i].chosen+2*v.chosen+4*first[i].targets);
                if (k==4 && (v.loaded!=first[i].loaded || v.chosen!=first[i].chosen))
                    return false;
            }
            last[i]=v;
        }
        auto old=words;
        for (int t=0; t<period; ++t)
            for (W &w : words) w=tick(w);
        for (int i=0; i<32; ++i)
            if (int((words[i]>>a)&7)!=contact(s.mode,(old[i]>>a)&7)) return false;
    }
    return seen==0xffffffffu && requests==65535;
}
int main() {
    if (!far()) return 1;
    std::cout<<"512 local schedules, both controller seeds, all 32 inputs passed\n";
    for (auto s : cases) {
        if (!full(s)) return 2;
        std::cout<<"Y="<<s.y<<" 2^"<<s.exponent<<" ray "<<s.site
                 <<" mode "<<s.mode<<" passed\n";
    }
    std::cout<<"1,600 direct visits, all pairs of requested addresses passed\n";
}
