// One monotone Rule 30 replay. The external controller sends logical
// launches only. This process has neither the cyclic table nor the tape.
// All depths, phases, the startup tick and pairs come from the same row.
#include "simd.hpp"
#include <algorithm>
#include <iostream>
#include <utility>

namespace {
using namespace simd;
using Update = void(*)(U*,U);
using I = std::int64_t;

template<class V>
__attribute__((always_inline)) inline void tick(U *p, U words) {
    constexpr U lanes=sizeof(V)/sizeof(U);
    for (U i=0; i<words; i+=lanes) {
        V x,y;
        std::memcpy(&x,p+i,sizeof(V));
        std::memcpy(&y,p+i+1,sizeof(V));
        V next=x ^ ((x>>1)|(y<<63)|(x>>2)|(y<<62));
        std::memcpy(p+i,&next,sizeof(V));
    }
}
void scalar(U *p,U words) { tick<U>(p,words); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void wide(U *p,U words) { tick<V256>(p,words); }
__attribute__((target("avx512f"))) void wider(U *p,U words) { tick<V512>(p,words); }
#else
constexpr auto wide=scalar, wider=scalar;
#endif

struct Limit {};
struct Station { U depth, phase; };

class World {
    // x[j] at t is laboratory site edge + t + j - margin.
    // The update uses only j,j+1,j+2, so this band is exact.
    static constexpr I margin=128;
    I edge;
    U words, until;
    Update advance;
    std::vector<U> x;
    U t=0, B=0, F=1, depth=0;
    std::vector<Station> stations;

    U bit(I j) const {
        if (j<0 || U(j)>=64*words) throw Limit{};
        return (x[j/64]>>(j%64))&1;
    }
    void step() {
        if (t==until) throw Limit{};
        advance(x.data(),words);
        ++t;
        if (t==2*F) {
            // Find the nearest high strictly west of the forward marker.
            for (depth=1; depth<=margin; ++depth)
                if (bit(margin-I(depth))) break;
            if (depth>margin) throw Limit{};
        }
        if (t>=3*F && bit(margin-I(depth)+1)) {
            std::cout<<"station "<<stations.size()<<' '<<depth<<' '<<t-3*F<<'\n';
            stations.push_back({depth,t-3*F});
            F*=8;
        }
    }
public:
    World(I e, const std::string &x0, U limit, Update update):
        edge(e),words((margin+x0.size()+63)/64),until(limit),advance(update),x(words+8) {
        for (U j=0; j<x0.size(); ++j)
            if (x0[j]=='1') x[(margin+j)/64]|=U(1)<<((margin+j)%64);
    }
    void wake() {
        U initial=bit(margin-edge), count=0;
        do {
            step();
            if (initial!=bit(margin-edge-I(t))) break;
            if (t==2*F) ++count;
        } while (true);
        B=t;
        std::cout<<"wake "<<B<<' '<<count<<std::endl;
    }
    void contact(U i, U n) {
        if (i>10 || n>until) throw Limit{};
        U unit=U(1)<<(3*i);
        if (B+n+4*unit>until) throw Limit{};
        while (stations.size()<=i) step();
        const auto s=stations[i];
        U target=B+n+s.phase+4*unit;
        if (target<=t) throw std::invalid_argument("late request");
        if (target>until) throw Limit{};
        while (t<target) step();
        I p=margin-I(s.depth);
        std::cout<<"pair "<<t<<' '<<edge+I(t)-I(s.depth)+1<<' '
                 <<bit(p)<<bit(p+1)<<std::endl;
    }
};
} // namespace

int main(int argc,char **argv) try {
    std::ios::sync_with_stdio(false);
    if (argc!=2) throw std::invalid_argument("usage: track_chime_ribbon backend");
    std::string name=argv[1], bits;
    auto update=select_backend(name,scalar,wide,wider);
    I e;
    U limit;
    if (!(std::cin>>e>>bits>>limit) || e < -16384 || e>1 ||
        bits.size()>16385 || bits[0]!='1' || bits.find_first_not_of("01")!=bits.npos ||
        e+I(bits.size())<1 || limit>(U(1)<<30))
        throw std::invalid_argument("expected left edge, finite patch and horizon");
    std::cout<<"backend "<<name<<'\n';
    World world(e,bits,limit,update);
    world.wake();
    U i,n;
    while (std::cin>>i>>n) world.contact(i,n);
} catch (Limit) {
    std::cout<<"limit\n";
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
