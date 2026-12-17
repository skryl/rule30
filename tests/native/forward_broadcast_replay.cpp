// Direct native replay. The two proof files supply only literal witness data.
// g++ -std=c++17 -O3 -march=native tests/native/forward_broadcast_replay.cpp -o /tmp/broadcast
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using W = uint64_t;
using U = unsigned __int128;
int bit(int x, int i) { return (x >> i) & 1; }
int reverse(int x) {
    int r=0;
    for (int j=0; j<5; ++j) r=(r<<1)|bit(x,j);
    return r;
}
template<int N> struct Tape {
    std::array<W,(N+63)/64> data{};
    void advance() {
        W carry=0;
        for (W &v:data) {
            W old=v;
            v^=(old<<1)|(old<<2)|carry;
            carry=(old>>62)|(old>>63);
        }
    }
    void flip(int i) { data[i/64]^=W(1)<<(i%64); }
    int at(int i) const { return (data[i/64]>>(i%64))&1; }
    int read(int i) const {
        int v=0;
        for (int j=4; j>=0; --j) v=2*v+at(i+j);
        return v;
    }
    U low() const { return U(data[0])|(U(data[1])<<64); }
};
using Row = Tape<24080>;
constexpr int width=4260;
using Window = Tape<width+5>;

struct Plan { int load,write,result,before,after,toggle,signA,signC,bias,swap; };
using Plans = std::vector<Plan>;

Plans plans() {
    std::ifstream file("Rule30/ForwardBroadcastPlans.lean");
    std::string line;
    Plans all;
    bool active=false;
    while (std::getline(file,line)) {
        if (line.find("def choices ")==0) active=true;
        if (line.find("def dates ")==0) break;
        size_t i=line.find("⟨");
        if (!active || i==std::string::npos) continue;
        std::vector<int> v;
        while (i<line.size()) {
            if (line[i]>='0' && line[i]<='9') {
                int n=0;
                while (i<line.size() && line[i]>='0' && line[i]<='9')
                    n=10*n+line[i++]-'0';
                v.push_back(n);
            } else if (line.compare(i,4,"true")==0) {
                v.push_back(1);
                i+=4;
            } else if (line.compare(i,5,"false")==0) {
                v.push_back(0);
                i+=5;
            } else ++i;
        }
        if (v.size()!=10) return {};
        all.push_back({v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9]});
    }
    return all;
}

bool seeds(std::array<Row,32> &data) {
    std::ifstream file("Rule30/ForwardBroadcastSource.lean");
    std::string line;
    int index=0;
    while (std::getline(file,line)) {
        size_t pos=line.find(" => 0x");
        if (pos==std::string::npos) continue;
        if (index>=32) return false;
        Row &x=data[reverse(index++)];
        for (int i=0; i<=416 && i/4<int(line.size()-pos-6); ++i) {
            char c=line.at(line.size()-1-i/4);
            int v=(c>='a' ? c-'a'+10 : c-'0');
            if (bit(v,i%4)) x.flip(416-i);
        }
    }
    return index==32;
}

// Run all gate inputs and confirm the actual selection with a single edit.
bool send(const std::array<Row,32> &data, std::array<Row,32> &output) {
    uint32_t seen=0;
    for (int v=0; v<32; ++v) {
        Row x=data[v];
        if (!x.at(416) || ((x.read(64)^v)&7)) return false;
        for (int t=0; t<6; ++t) x.advance();
        int w=x.read(64), a=bit(v,0);
        if ((v^w)!=(a ? 3 : 5)) return false;
        for (int edit=0; edit<3; ++edit) {
            Row z=x;
            if (edit) z.flip(64+edit);
            int sel=bit(z.read(64),2-a);
            for (int t=0; t<20; ++t) z.advance();
            int y=z.read(64);
            if (((w^y)&24)!=(sel ? 16 : 8)) return false;
            if (!edit) {
                seen|=1u<<y;
                output[y]=z;
            }
        }
    }
    if (seen!=0xffffffffu) return false;
    for (int i=0; i<32; ++i)
        for (int j=0; j<=468; ++j)
            if (output[i].at(j)!=(j>=64 && j<=68 ? bit(i,j-64) : output[0].at(j)))
                return false;
    return true;
}

// Produce all 32 incoming prefixes by evolving the ordinary senders.
// At every one of the 32 distances D and E can each vary independently.
bool launch(const std::array<Row,32> &output, std::array<Window,32> &fronts) {
    uint32_t seen=0;
    for (int v=0; v<32; ++v) {
        Row x=output[v];
        int now=0;
        for (int a=24039; a<24071; ++a) {
            int h=(a-470)/2;
            for (; now<h; ++now) x.advance();
            int code=16*((a-469)%2)+(h+8*bit(v,4))%16;
            Window line;
            for (int i=0; i<width; ++i)
                if (x.at(a-width+i)) line.flip(i);
            if (seen&(1u<<code)) {
                if (fronts[code].data!=line.data) return false;
            } else {
                fronts[code]=line;
                seen|=1u<<code;
            }
        }
    }
    return seen==0xffffffffu;
}

int step(int mode, int v) {
    int change=bit(mode,3)^(bit(mode,1)&bit(v,0))^(bit(mode,2)&bit(v,1));
    return (v&7)^1^(2*bit(mode,0))^(4*change);
}
struct Report { int loaded,result,choice,data; };
bool replay(const uint8_t *x, const uint8_t *y, int mode, const Plan &p, Report &out) {
    int l=x[p.load]&7,w=x[p.write]&7,r=x[p.result]&7;
    int mu=bit(step(mode,step(mode,0)),2);
    int mask=bit(w,1)^((mu^p.toggle)&bit(l,0))^p.bias;
    if ((l^w)!=((1-p.signA)+2*p.toggle+4*p.signC)) return false;
    if ((l^r)!=(1+2*p.toggle+4*mask)) return false;
    if ((y[p.load]&7)!=l || (y[p.write]&7)!=(w^2) || !bit(y[p.result]^r,2)) return false;
    int chosen=bit(l,2)^p.swap;
    if (((x[p.before]^x[p.after])&24)!=(chosen ? 8 : 16)) return false;
    out={l,r,chosen,x[p.before]>>3};
    return true;
}

bool long_runs(const Plans &all, const std::array<Window,32> &fronts) {
    if (all.size()!=512) return false;
    constexpr int count=2129;
    std::vector<std::array<uint8_t,count>> traces(1024);
    for (int p=0; p<32; ++p)
    for (int v=0; v<32; ++v) {
        Window x=fronts[p];
        for (int j=0; j<5; ++j)
            if (bit(v,j)) x.flip(width+j);
        for (auto &field:traces[32*p+v]) {
            field=x.read(width);
            x.advance();
        }
    }
    for (int p=0; p<32; ++p)
    for (int m=0; m<16; ++m) {
        Plan z=all[16*p+m];
        if (!(z.load<z.write && z.write<z.result && z.result<count &&
              z.load<z.before && z.before<z.after && z.after<count)) return false;
        uint32_t complete=0;
        for (int v=0; v<32; ++v) {
            Report r;
            const auto &x=traces[32*p+v], &y=traces[32*(p^8)+v];
            if (!replay(x.data(),y.data(),m,z,r)) return false;
            if (v==0 && !bit(step(m,step(m,0)),2) && !bit(r.loaded^r.result,2)) return false;
            complete|=1u<<(r.loaded+8*r.data);
            for (int high=0; high<4; ++high) {
                const auto &next=traces[32*p+step(m,v)+8*high];
                if ((next[z.load]&7)!=r.result) return false;
            }
        }
        if (complete!=0xffffffffu) return false;
    }
    return true;
}

struct Short { int sender,site,mode; Plan plan; };
const Short examples[]={
    {8,71,14,{0,3532,4994,148,228,0,1,1,1,0}},
    {18,73,3,{543,1557,2271,924,1320,1,0,1,1,0}},
};
U tick(U x) { return x^((x<<1)|(x<<2)); }
bool short_runs(const std::array<Row,32> &data) {
    for (auto s:examples) {
        Plan p=s.plan;
        uint32_t complete=0,requests=0;
        for (int i=0; i<32; ++i) {
            U row=data[s.sender].low()^(U(i)<<s.site);
            Report first{},last{};
            for (int k=0; k<5; ++k) {
                U x=row;
                for (int t=0; t<26; ++t) x=tick(x);
                U y=x^(U(1)<<68),z=x^(U(1)<<67);
                int old=(x>>s.site)&7;
                std::array<uint8_t,5000> a{},b{},c{};
                for (int t=0; t<5000; ++t) {
                    a[t]=(x>>s.site)&31;
                    b[t]=(y>>s.site)&31;
                    c[t]=(z>>s.site)&31;
                    x=tick(x);y=tick(y);z=tick(z);
                }
                for (int t:{p.load,p.write,p.result}) if ((a[t]^c[t])&7) return false;
                Report out;
                if (!replay(a.data(),b.data(),s.mode,p,out)) return false;
                if (!k) {
                    first=out;
                    complete|=1u<<(out.loaded+8*out.data);
                } else {
                    if (out.loaded!=last.result) return false;
                    if (k==1) requests|=1u<<(first.choice+2*out.choice+4*first.data);
                    if (k==4 && first.loaded!=out.loaded) return false;
                }
                last=out;
                for (int t=5000; t<32768-26; ++t) x=tick(x);
                if ((x^row)&((U(1)<<s.site)-1)) return false;
                row=x;
                for (int t=0; t<26; ++t) x=tick(x);
                if (int((x>>s.site)&7)!=step(s.mode,old)) return false;
            }
        }
        if (complete!=0xffffffffu || requests!=65535) return false;
    }
    return true;
}

int main() {
    std::array<Row,32> data{},output{};
    std::array<Window,32> fronts{};
    if (!seeds(data) || !send(data,output)) return 1;
    std::cout<<"32 sender programs and first-write edits passed\n";
    if (!launch(output,fronts)) return 2;
    std::cout<<"1,024 direct long arrivals passed\n";
    if (!long_runs(plans(),fronts)) return 3;
    std::cout<<"512 schedules, all 32 inputs, alternate commands and reloads passed\n";
    if (!short_runs(data)) return 4;
    std::cout<<"320 complete short visits and input programs passed\n";
}
