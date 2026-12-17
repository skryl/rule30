// Independent Rule 30 replay. No schedules or truth tables are imported.
// g++ -std=c++17 -O3 -march=native tests/native/forward_quarter_replay.cpp -o /tmp/quarter
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using U=unsigned __int128;
int bit(U x, int j) { return int((x>>j)&1); }
U flip(int j) { return U(1)<<j; }
int pulse(U x, int u) { return bool((x>>(u-2))&3); }
U step(U x) { return x^((x<<1)|(x<<2)); }
U run(U x, int ticks) {
    while (ticks--) x=step(x);
    return x;
}

struct Turn { int load,read,finish,control; };

// The arms point at rows beginning two ticks before a pulse disagreement.
Turn select(const U *a, const U *b, int u) {
    auto active=pulse(a[2],u) ? a : b;
    int start=(pulse(active[3],u)||pulse(active[4],u)) ? 2 : 0;
    for (int length=1; length<=3; ++length)
    for (int i=start; i+length<=start+3; ++i) {
        int j=i+length;
        if (bit(a[j],u)!=bit(b[i],u) || bit(b[j],u)==bit(a[i],u)) continue;
        for (int t=j-1; t>=i; --t) {
            if (pulse(a[t],u)==pulse(b[t],u)) continue;
            U y=pulse(a[t],u) ? a[t] : b[t];
            return {i,t,j,bit(y,u-2) ? u-2 : u-1};
        }
    }
    return {-1,-1,-1,-1};
}

// Check the entire pair of five-mask neighborhoods, including the
// low-phase one-cell comparison and the upper two-tick report.
bool local() {
    constexpr int u=10;
    std::array<std::array<U,6>,2048> paths;
    for (int i=0; i<2048; ++i) {
        auto &v=paths[i];
        v[0]=i;
        for (int t=1; t<6; ++t) v[t]=step(v[t-1]);
        bool lone=true;
        for (int t=0; t<5; ++t) lone&=pulse(v[t],u)==(t==2);
        if (lone) return false;
    }
    int n=0, lengths=0;
    for (const auto &a:paths) for (const auto &b:paths) {
        if (pulse(a[2],u)==pulse(b[2],u)) continue;
        auto t=select(a.data(),b.data(),u);
        if (t.load<0) return false;
        lengths|=1<<(t.finish-t.load);
        ++n;
        for (const auto *v:{a.data(),b.data()}) {
            U x=v[t.read];
            if (bit(x,t.control)!=pulse(x,u)) return false;
            if (!bit(x,t.control)) {
                U y=run(x^flip(t.control),t.finish-t.read);
                if (bit(y,u)==bit(v[t.finish],u)) return false;
            }
        }
    }
    std::cout<<n<<" differing pulse pairs passed\n";
    for (U x=0; x<32; ++x) {
        int j=bit(x,1) ? 4 : 3;
        int d=1+(bit(x,1)&bit(x,3));
        if (bit(run(x,d)^x,j)!=bit(x,2) || !bit(run(x,d)^run(x^flip(2),d),j)) return false;
    }
    return lengths==14;
}

constexpr int levels=10;
constexpr int period(int i) { return 1024<<i; }
constexpr int samples=1<<levels;
using Track=std::array<int,levels+1>;

struct Stage { int source,target,start,load,read,finish,control; };
using Chain=std::array<Stage,levels>;

bool calendar(const U *x, const Track &s, Chain &out) {
    int start=0;
    for (int i=0; i<levels; ++i) {
        int p=period(i), u=s[i+1], t=start+4;
        while (t<start+4+p && pulse(x[t],u)==pulse(x[t+p],u)) ++t;
        if (t==start+4+p) return false;
        t-=2;
        auto w=select(x+t,x+t+p,u);
        if (w.load<0) return false;
        out[i]={s[i],u,start,t+w.load,t+w.read,t+w.finish,w.control};
        start=out[i].finish;
    }
    return true;
}

int count=0;
bool visits(const U *x, const Chain &z) {
    for (int i=0; i<levels; ++i) {
        auto s=z[i];
        int u=s.target,p=period(i);
        int from=bit(x[s.start],s.source), ctrl=bit(x[s.read],s.control);
        int action=bit(x[s.finish]^x[s.load],u);
        int seen=0;
        for (int k=0; k<8; ++k) {
            auto y=x+p*k;
            U l=y[s.load], w=y[s.finish], r=y[s.read];
            int a=bit(y[s.start],s.source), b=bit(l,u), c=bit(r,s.control), d=bit(w,u);
            if ((a^from)!=(k&1) || (c^ctrl)!=(k&1) || (b^d^action)!=(k&1)) return false;
            if (bit(y[s.load+p],u)!=d || c!=pulse(r,u)) return false;
            if (!c && bit(run(r^flip(s.control),s.finish-s.read),u)==d) return false;
            if (i && bit(x[period(i-1)*(2*k)+z[i-1].finish],s.source)!=a) return false;
            int j=bit(w,u-1) ? u+2 : u+1;
            int delay=1+(bit(w,u-1)&bit(w,u+1));
            if (bit(y[s.finish+delay]^w,j)!=d) return false;
            U changed=w^flip(u);
            if (bit(run(changed,delay),j)==bit(y[s.finish+delay],j) ||
                bit(run(changed,p+s.load-s.finish),u)==d) return false;
            U band=flip(u)-flip(s.source);
            U alt=(l&~band)|(y[s.load+p]&band);
            if (bit(run(alt,s.finish-s.load),u)==d ||
                bit(run(alt,p),u)==d) return false;
            seen|=1<<(a+2*b);
            ++count;
        }
        if (seen!=15) return false;
    }
    return true;
}

bool replay(U seed) {
    std::vector<U> rows(12*period(levels-1)+4096);
    rows[0]=seed;
    for (size_t i=1; i<rows.size(); ++i) rows[i]=step(rows[i-1]);
    Track s;
    for (int i=0; i<=levels; ++i) {
        U d=rows[period(i)]^rows[0];
        int j=0;
        while (j<126 && !bit(d,j)) ++j;
        if (j>=126 || j<10+i || (i && j<=s[i-1])) return false;
        s[i]=j;
    }
    std::array<std::array<bool,samples>,4> seen{};
    for (int m=0; m<samples; ++m) {
        auto x=rows.data()+m*period(0);
        Chain stages;
        if (!calendar(x,s,stages)) return false;
        if (m<4 && !visits(x,stages)) return false;
        std::array<int,4> word{};
        for (int i=0; i<levels; ++i) {
            auto v=stages[i];
            word[0]|=bit(x[v.start],v.source)<<i;
            word[1]|=bit(x[v.read],v.control)<<i;
            word[2]|=bit(x[v.load]^x[v.finish],v.target)<<i;
            word[3]|=word[i%3]&(1<<i);
        }
        for (int z=0; z<4; ++z) {
            if (seen[z][word[z]]) return false;
            seen[z][word[z]]=true;
        }
    }
    return true;
}
int main() {
    if (!local()) return 1;
    for (uint64_t x:{1ULL,7ULL,0x203ULL,0x24acd578d7ULL})
        if (!replay(x)) return 2;
    std::cout<<count<<" direct stage visits and 16 complete ten-bit enumerations passed\n";
}
