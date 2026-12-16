// A raw 128-ray window and four compact auxiliary chains.
// Each contact reads four ordinary cells in the CURRENT row.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr int count=4;

struct Band {
    U lo[count]{}, hi[count]{};
    bool read(int lane, int k) const {
        return ((k < 64 ? lo[lane] : hi[lane]) >> (k%64)) & 1;
    }
    int face(int i, int k) const {
        return (read(i,k)<<3) | (read(i,k+3)<<2) | (read(i,k+4)<<1) | read(i,k+5);
    }
};

template<class V>
__attribute__((always_inline)) inline void ticks(Band &s, U n) {
    constexpr int groups=2*count*sizeof(U)/sizeof(V);
    V bank[groups];
    static_assert(sizeof(bank)==sizeof(s));
    std::memcpy(bank,&s,sizeof(s));
    for(U t=0;t<n;++t) {
        for(int i=0;i<groups;++i) {
            V v{};
            if constexpr(groups>1) {
                if(i<groups/2) v=bank[i+groups/2];
            }
#ifdef X86_DISPATCH
            else v=__builtin_shufflevector(bank[i],V{},4,5,6,7,8,9,10,11);
#endif
            bank[i]^=(bank[i]>>1)|(bank[i]>>2)|(v<<62)|(v<<63);
        }
    }
    std::memcpy(static_cast<void *>(&s),bank,sizeof(s));
}
void scalar(Band &s, U n) { ticks<U>(s,n); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(Band &s, U n) { ticks<V256>(s,n); }
__attribute__((target("avx512f,popcnt"))) void avx512(Band &s, U n) { ticks<V512>(s,n); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

constexpr int first=105; // first active ray is −7
constexpr U interval=U(1)<<21; // the 21 binary startup filters
struct Message { int tag=0; bool pulse=false; };

struct Cell {
    int phase=0, slot=0; // 0 empty, 1 increment only, 2 increment + selected pulse
    void step(Message &v, bool hit, int rule) {
        int prev=phase;
        if(v.pulse) phase=(phase+1)%8;
        if(v.tag<0) return;
        int old=slot;
        bool chosen=v.pulse && (v.tag!=2 || prev==(rule ? 3 : 5));
        slot=hit ? 1+chosen : 0;
        v.pulse=(v.pulse && !hit) || old==2;
        v.tag=hit ? -1 : (v.tag+(old!=0))%3;
    }
};

struct Chain {
    Cell cell[first+1];
    int rule=0, tape=0, phase=0;
    bool skipped=false;
    Message launch() {
        if(!skipped) {skipped=true; return {0,false};}
        int p=phase;
        phase=(phase+1)%8;
        return {0,p==(tape ? 3 : 5)};
    }
};
// Only for printing first visits and retries. Nothing below supplies
// control signals to the network.
struct Monitor {
    int count=0, deepest=first+1;
    bool ended=false;
    void observe(int i, U t, int k, int tag, int face) {
        if((ended && tag!=0) || (!ended && k>=deepest)) return;
        std::cout<<i<<' '<<count++<<' '<<t<<' '<<k-112<<' '<<tag<<' '<<face<<std::endl;
        deepest=k;
        ended=(tag==0);
    }
};
}

int main(int argc,char **argv) try {
    if(argc!=3) throw std::invalid_argument("backend and visits required");
    std::string backend=argv[1];
    int target=std::stoi(argv[2]);
    if(target<1||target>3) throw std::invalid_argument("choose 1 to 3 visits");

    auto step=select_backend(backend,scalar,avx2,avx512);
    Band b;
    Chain net[count];
    Monitor log[count];
    for(int i=0;i<count;++i) {
        if(!(std::cin>>b.lo[i]>>b.hi[i]>>net[i].tape>>net[i].rule))
            throw std::invalid_argument("four packed seeds and input/table bits required");
    }
    std::cout<<backend<<std::endl;
    // At n=0 the uninterrupted background passes every flag and the
    // startup filter discards the pulse. All delay states stay empty.
    for(auto &a:net) a.launch();
    U t=2+interval;
    step(b,t);
    for(;;) {
        Message v[count];
        for(int i=0;i<count;++i) v[i]=net[i].launch();
        U used=0;
        for(int k=first;k>=0;--k) {
            bool quiet=true;
            for(int i=0;i<count;++i) {
                if(log[i].count>=target) continue;
                int a=b.face(i,k);
                bool hit=bool(a&8) != (bool(a&1) && (bool(a&4)==bool(a&2)));
                if(v[i].tag>=0 && v[i].pulse && hit)
                    log[i].observe(i,t,k,v[i].tag,a);
                net[i].cell[k].step(v[i],hit,net[i].rule);
                if(v[i].tag>=0 || v[i].pulse) quiet=false;
            }
            if(quiet) break;
            if(!k) throw std::runtime_error("ray band too short");
            step(b,1);
            ++t;
            ++used;
        }
        bool done=true;
        for(auto &q:log) if(q.count<target) done=false;
        if(done) break;
        if(t>U(1)<<32) throw std::runtime_error("writer did not arrive");
        step(b,interval-used);
        t+=interval-used;
    }
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
