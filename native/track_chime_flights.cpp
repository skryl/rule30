// Four independent raw singleton derivatives in a closed 128-ray band.
// Observe the eastern then western site of each westbound pair. The
// calendar, rule table and tape are deliberately absent from this runner.
#include "simd.hpp"
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr int jobs=4;
struct Bank {
    U low[jobs]{}, high[jobs]{};
    bool at(int i, int k) const {
        return ((k<64 ? low[i] : high[i]) >> (k%64)) & 1;
    }
};

template<class V>
__attribute__((always_inline)) inline void sweep(Bank state,int limit,unsigned char* data) {
    constexpr int groups=2*jobs*sizeof(U)/sizeof(V);
    V b[groups];
    static_assert(sizeof(b)==sizeof(state));
    std::memcpy(b,&state,sizeof(b));
    std::array<U,jobs> alive{};
    for(int t=1;t<=limit+62;++t) {
        // In the moving frame the initial high is bit 127. Higher
        // positions stay blank forever so the truncated band is exact.
        for(int k=0;k<groups;++k) {
            V next{};
            if constexpr(groups>1) {
                if(k<groups/2) next=b[k+groups/2];
            }
#ifdef X86_DISPATCH
            else next=__builtin_shufflevector(b[k],V{},4,5,6,7,8,9,10,11);
#endif
            b[k]^=(b[k]>>1)|(b[k]>>2)|(next<<62)|(next<<63);
        }
        std::memcpy(static_cast<void*>(&state),b,sizeof(state));
        for(int i=0;i<jobs;++i) {
            U mask=(alive[i]<<1)|U(t<=limit);
            U keep=0;
            while(mask) {
                int k=__builtin_ctzll(mask);
                mask&=mask-1;
                // k=0 is the first full pair, at moving rays 13,14.
                bool rear=state.at(i,126-2*k), front=state.at(i,125-2*k);
                if(rear&&front) {
                    if(k==62) throw std::runtime_error("flight leaves the observed ray band");
                    keep|=U(1)<<k;
                } else data[i*limit+t-k-1]=2*k+int(rear);
            }
            alive[i]=keep;
        }
    }
}
void scalar(Bank x,int n,unsigned char* out) { sweep<U>(x,n,out); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(Bank x,int n,unsigned char* out) { sweep<V256>(x,n,out); }
__attribute__((target("avx512f,popcnt"))) void avx512(Bank x,int n,unsigned char* out) { sweep<V512>(x,n,out); }
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif
}

int main(int argc,char** argv) try {
    if(argc!=3) throw std::invalid_argument("usage: flights backend launches");
    std::string backend=argv[1];
    int n=std::stoi(argv[2]);
    if(n<1||n>(1<<25)) throw std::invalid_argument("invalid replay length");
    auto run=select_backend(backend,scalar,avx2,avx512);
    Bank x;
    for(int i=0;i<jobs;++i) {
        if(!(std::cin>>x.low[i]>>x.high[i])||!(x.high[i]>>63))
            throw std::invalid_argument("four ray bands ending in a high required");
    }
    std::vector<unsigned char> out(n*jobs,255);
    run(x,n,out.data());
    std::cout<<backend<<'\n';
    std::cout.write(reinterpret_cast<const char*>(out.data()),out.size());
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
