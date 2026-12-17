// Independent increasing-ray Rule 30 replay. Only literal schedules and
// initial rows are read from the two Lean files.
// g++ -std=c++17 -O3 -march=native tests/native/forward_lanes_replay.cpp -o /tmp/lanes
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

template<size_t N> using Tape=std::bitset<N>;
template<size_t N> void run(Tape<N> &x, int ticks=1) {
    for (int i=0; i<ticks; ++i) x ^= (x<<1)|(x<<2);
}
template<size_t N> int read(const Tape<N> &x, int site) {
    int r=0;
    for (int i=4; i>=0; --i) r=2*r+x[site+i];
    return r;
}
int bit(int x, int i) { return (x>>i)&1; }
int reversed(int x) {
    int y=0;
    for (int i=0; i<5; ++i) y=2*y+bit(x,i);
    return y;
}
template<size_t N> Tape<N> seed(int which) {
    std::ifstream src("Rule30/ForwardBroadcastSource.lean");
    std::string line;
    int n=0;
    while (std::getline(src,line)) {
        if (line.find(" => 0x")==std::string::npos || reversed(n++)!=which) continue;
        Tape<N> x;
        for (int i=0; i<=416 && i/4<int(line.size()-line.find(" => 0x")-6); ++i) {
            char c=line.at(line.size()-1-i/4);
            int v=c>='a' ? c-'a'+10 : c-'0';
            if (416-i<int(N)) x[416-i]=bit(v,i%4);
        }
        return x;
    }
    return {};
}

struct Plan { int load,first,second,close,before,after,sa,sb,left,right,flip,swap; };
std::vector<Plan> schedules() {
    std::ifstream src("Rule30/ForwardLanesPlans.lean");
    std::string line;
    std::vector<Plan> a;
    bool active=false;
    while (std::getline(src,line)) {
        if (line.find("def choices ")==0) active=true;
        if (line.find("def plan ")==0) break;
        if (!active || line.find("⟨")==std::string::npos) continue;
        std::vector<int> v;
        for (size_t j=0; j<line.size();) {
            if (line[j]>='0' && line[j]<='9') {
                int r=0;
                do r=10*r+line[j++]-'0'; while (j<line.size() && line[j]>='0' && line[j]<='9');
                v.push_back(r);
            } else if (line.compare(j,4,"true")==0) {
                v.push_back(1);
                j+=4;
            } else if (line.compare(j,5,"false")==0) {
                v.push_back(0);
                j+=5;
            } else ++j;
        }
        if (v.size()!=12) return {};
        a.push_back({v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9],v[10],v[11]});
    }
    return a;
}

constexpr int ticks=2129;
using Trace=std::array<uint8_t,ticks>;
template<size_t N> Trace trace(Tape<N> x, int site) {
    Trace r;
    for (auto &word:r) { word=read(x,site); run(x); }
    return r;
}
int returned(int m, int v) {
    int c=bit(m,3)^(bit(m,1)&bit(v,0))^(bit(m,2)&bit(v,1));
    return (v&7)^1^(bit(m,0)<<1)^(c<<2);
}
bool local(const Trace &x, int a, int b, int m, Plan p) {
    if (!(202<=p.load && p.load<p.first && p.first<p.second && p.second<=p.close &&
          p.close<ticks && p.load<p.before && p.before<p.after && p.after<ticks)) return false;
    int l=x[p.load], w=x[p.first], y=x[p.second], z=x[p.close];
    int mu=bit(returned(m,returned(m,0)),2);
    int q=bit(l,0)^p.left;
    int r=bit(w,1)^((1^mu^p.flip)&bit(w,0))^p.right;
    int d=bit(l,2)^p.swap;
    if (bit(l^x[a],0)!=p.sa || bit(l^x[b],1)!=p.sb) return false;
    if (((l^w)&15)!=(q ? 4 : 8) || ((w^y)&12)!=(r ? 4 : 8)) return false;
    if (((z^l)&7)!=(1+2*p.flip+4*(q^r)) || bit(z^y,2)) return false;
    return ((x[p.before]^x[p.after])&24)==(d ? 8 : 16);
}

// All timing offsets for a long passage are relative to the sender's
// contact. Test each single-site comparison in a separate continuation.
template<size_t N> bool relay(Tape<N> x, int from, int to, int depart,
                             int arrive, int sign, int guard) {
    if (arrive<=depart || from+2*(arrive-depart)!=to) return false;
    run(x,depart);
    int sent=x[from];
    auto y=x;
    y.flip(from);
    for (int t=depart; t<arrive-1; ++t) {
        if (x[from+1] || x[from]==y[from]) return false;
        run(x); run(y);
        from+=2;
    }
    int old=x[to], incoming=x[to-2];
    if (incoming!=(sent^sign) || x[to-1]!=guard || y[to-1]!=guard ||
        y[to]!=old || y[to-2]==incoming) return false;
    run(x); run(y);
    return x[to]==(old^(guard|incoming)) && y[to]==(old^(guard|(1-incoming)));
}

int offset(int site, int i) {
    if ((site+i)%2) return 16;
    return i==0 ? 201 : 202;
}

bool long_runs() {
    auto plans=schedules();
    if (plans.size()!=512) return false;
    constexpr int s=24039;
    auto x=seed<24128>(8);
    if (!x[416]) return false;
    run(x,26);
    int q=x[68];
    run(x,(s-470)/2);
    uint32_t seen=0;
    for (int gap=32; gap<64; ++gap) {
        int b=s+gap, h=(b-470)/2, delay=h-(s-470)/2;
        int code=16*((b-469)%2)+(h+8*q)%16;
        seen|=1u<<code;
        for (int k=0; k<2; ++k) {
            auto z=x;
            if (k) z.flip(b);
            for (int i=0; i<2; ++i) {
                int j=i^(gap%2);
                int t=offset(s,j), u=delay+offset(b,i);
                const char *wave=(b+i)%2 ? "1101001011010010" : "0000011011111001";
                int base=(s-470)/2+8*q;
                int sign=wave[(base+t)%16]^wave[(base+u-1)%16];
                if (!relay(z,s+j,b+i,t,u,sign,k*i)) return false;
            }
        }
        auto y=x;
        run(y,delay);
        if (read(y,b)) return false;
        // The earliest bit in the cone of the last event is b-4256.
        Tape<4265> header;
        for (int i=0; i<4260; ++i) header[i]=y[b-4260+i];
        std::array<Trace,32> paths;
        for (int v=0; v<32; ++v) {
            auto z=header;
            for (int i=0; i<5; ++i) z[4260+i]=bit(v,i);
            paths[v]=trace(z,4260);
        }
        for (int m=0; m<16; ++m) {
            auto p=plans[16*code+m];
            uint32_t covered=0;
            for (int v=0; v<32; ++v) {
                const auto &r=paths[v];
                if (!local(r,offset(b,0),offset(b,1),m,p)) return false;
                covered|=1u<<r[p.load];
                if (!v && !bit(returned(m,returned(m,0)),2) &&
                    !bit(r[p.close]^r[p.load],2)) return false;
                for (int high=0; high<4; ++high)
                    if ((r[p.close]^paths[returned(m,v)+8*high][p.load])&7) return false;
            }
            if (covered!=0xffffffffu) return false;
        }
    }
    return seen==0xffffffffu;
}

struct Station { int site,mode,a,b; Plan p; };
struct Example { int seed; Station early,late; int signA,signB; };
constexpr Example cases[]={
    {8,{65,14,44,22,{286,616,1180,1412,540,1256,1,1,0,0,0,1}},
       {71,14,47,25,{654,884,908,958,693,1093,0,0,0,0,0,1}},0,1},
    {2,{65,14,138,141,{214,722,1444,1580,540,1256,1,0,0,0,1,0}},
       {73,8,142,145,{607,967,1309,1483,698,1278,1,0,0,0,0,1}},1,0},
};

bool short_runs() {
    for (auto e:cases) {
        auto s=e.early, b=e.late;
        uint32_t complete=0;
        for (int v=0; v<32; ++v) {
            auto x=seed<128>(e.seed);
            for (int i=0; i<5; ++i) if (bit(v,i)) x.flip(b.site+i);
            run(x,26);
            Tape<128> edit;
            int prev=-1, sent=-1, lock=-1;
            for (int k=0; k<=32; ++k) {
                auto t=trace(x,s.site);
                if (!local(t,s.a,s.b,s.mode,s.p) ||
                    (sent!=-1 && ((t[s.p.load]^sent)&7))) return false;
                sent=t[s.p.close];
                if (k%8==0) {
                    auto r=trace(x,b.site);
                    if (!local(r,b.a,b.b,b.mode,b.p) ||
                        (prev!=-1 && ((r[b.p.load]^prev)&7))) return false;
                    prev=r[b.p.close];
                    if (!k) complete|=1u<<r[b.p.load];
                    int guard=bit(r[b.b-1],0);
                    if (guard==lock) return false;
                    lock=guard;
                    if (!relay(x,s.site,b.site,s.a,b.a,e.signA,0) ||
                        !relay(x,s.site+1,b.site+1,s.b,b.b,e.signB,guard)) return false;
                    auto w=x;
                    run(w,b.a);
                    auto z=w;
                    z.flip(b.site);
                    run(w,32768+b.b-1-b.a);run(z,32768+b.b-1-b.a);
                    if (w[b.site]==guard || z[b.site]!=guard) return false;
                    if (!k) {
                        edit=x;
                        run(edit,b.p.first);
                        edit.flip(b.site+1);
                        run(edit,32768-b.p.first);
                    } else {
                        auto c=trace(edit,b.site);
                        if (!local(c,b.a,b.b,b.mode,b.p)) return false;
                        if (((c[b.p.load]^r[b.p.load])&7)!=(2+4*((k/8)%2))) return false;
                        run(edit,32768);
                    }
                }
                run(x,4096);
            }
        }
        if (complete!=0xffffffffu) return false;
    }
    return true;
}

int main() {
    if (!long_runs()) return 1;
    std::cout<<"32 long gaps, 128 isolated comparisons, 512 schedules and all inputs passed\n";
    if (!short_runs()) return 2;
    std::cout<<"2112 sender and 320 receiver visits, gate and command edits passed\n";
}
