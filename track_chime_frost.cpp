// A raw 128-ray window and four compact auxiliary chains.
// Each contact consumes one ordinary cell. Two per westward step.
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

constexpr int first=105; // bit 105 is ray zero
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
        std::cout<<i<<' '<<count++<<' '<<t<<' '<<k-first<<' '<<tag<<' '<<face<<std::endl;
        deepest=k;
        ended=(tag==0);
    }
};
}

int main(int argc,char **argv) try {
    bool pins=false, flight=false;
    if(argc<3) throw std::invalid_argument("backend and visits required");
    for (int j=3;j<argc;++j) {
        std::string flag(argv[j]);
        if(flag=="--pins") pins=true;
        else if(flag=="--flight") flight=true;
        else throw std::invalid_argument("unexpected argument");
    }
    std::string backend=argv[1];
    int target=std::stoi(argv[2]);
    if(target<1||target>3) throw std::invalid_argument("choose 1 to 3 visits");

    auto step=select_backend(backend,scalar,avx2,avx512);
    Band b;
    Chain net[count];
    Monitor log[count];
    for(int i=0;i<count;++i) {
        if(!(std::cin>>b.lo[i]>>b.hi[i])) throw std::invalid_argument("four seeds required");
        // In pin mode there is no auxiliary input column. Load the
        // single payload bit from its raw socket on the first update.
        if(pins) net[i].tape=b.read(i,first+21);
        else std::cin>>net[i].tape;
        if(!(std::cin>>net[i].rule)) throw std::invalid_argument("missing rule bit");
    }
    std::cout<<backend<<std::endl;
    // At n=0 the blank west passes the entire initial trial and the
    // startup filter discards the pulse. All delay states stay empty.
    for(auto &a:net) a.launch();
    U t=interval;
    step(b,t);
    for(;;) {
        Message v[count];
        for(int i=0;i<count;++i) v[i]=net[i].launch();
        U used=0;

        // At n+8+h the two physical output bits on the ray pair
        // scanned at n+h form the westbound header. Separate copies
        // from this launch test the two fastest west dependencies.
        std::array<Band,9> echo{};
        Band rear=b, ahead=b;
        if(flight) {
            echo[0]=b;
            for(int i=0;i<count;++i) {
                rear.hi[i]^=U(1)<<(first+15-64);
                ahead.hi[i]^=U(1)<<(first+14-64);
            }
            for(int j=1;j<=8;++j) {
                echo[j]=echo[j-1];
                step(echo[j],1);
                step(rear,1);
                step(ahead,1);
                if(j<8) for(int i=0;i<count;++i) {
                    int a=first+15-2*j;
                    const auto& ref=echo[j];
                    if(!(ref.read(i,a)&&ref.read(i,a+1)&&
                         ref.read(i,a)!=rear.read(i,a)&&ref.read(i,a-1)!=ahead.read(i,a-1)))
                        throw std::runtime_error("physical header launch failed");
                }
            }
        }
        for(int k=first;k>0;k-=2) {
            bool quiet=true;
            for(int i=0;i<count;++i) {
                if(log[i].count>=target) continue;
                int pair=(int(b.read(i,k))<<1) | int(b.read(i,k-1));
                if(flight && v[i].tag>=0) {
                    const auto& ref=echo[8];
                    if(k<2) throw std::runtime_error("diagnostic ray band too short");
                    bool intact=ref.read(i,k-1)!=rear.read(i,k-1)&&ref.read(i,k-2)!=ahead.read(i,k-2);
                    if(intact!=(ref.read(i,k)&&ref.read(i,k-1)))
                        throw std::runtime_error("marker and causal break differ");
                }
                for(int side=0;side<2;++side) {
                    bool high=(pair>>(1-side))&1;
                    if(flight) {
                        // The controller sees only the missing high.
                        high=!echo[8].read(i,k-side);
                        if(v[i].tag>=0) for(int j=0;j<8;++j)
                            if(echo[j].read(i,k-side)!=high)
                                throw std::runtime_error("diagonal signature differs");
                    }
                    if(v[i].tag>=0 && v[i].pulse && high)
                        log[i].observe(i,t,k-side,v[i].tag,pair);
                    if(log[i].count>=target) break;
                    net[i].cell[k-side].step(v[i],high,net[i].rule);
                }
                if(v[i].tag>=0 || v[i].pulse) quiet=false;
            }
            if(quiet) break;
            if(k==1) throw std::runtime_error("ray band too short");
            if(flight) {
                for(int j=0;j<8;++j) echo[j]=echo[j+1];
                step(echo[8],1);
                step(rear,1);
                step(ahead,1);
            }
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
