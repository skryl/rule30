// Search the period-14 diagonal carrier for two-input instruction fields.
// At step t, bit k is the actual site 2-k-t.  Each lane is a whole seed.
// First argument is site -i, second site -j. The truth-table index is A+2B.
// A candidate has restored the prescribed left exterior through -t, and
// the next two sites supply a carry class for the growing word.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <utility>

namespace {
using namespace simd;
using Fields = std::array<U,16>;
struct Search {
    int width, ticks;
    U mask, base;
    std::vector<U> fill;
    std::vector<unsigned char> out;
    explicit Search(int w, int t) : width(w),ticks(t),mask((U(4)<<w)-1),base(0),out(U(1)<<w) {
        constexpr U word=0x1e98;
        std::array<U,7> phase{};
        U a=word;
        for(int i=0;i<7;++i){
            phase[i]=a;
            a |= a<<14;
            a=((a>>2)^((a>>1)|a))&16383;
        }
        if(a!=word) throw std::logic_error("invalid background cycle");
        for(int j=0;j<w;j++) base|=((word>>(j%14))&1)<<(j+2);
        for(int j=0;j<t;j++) {
            U e=phase[(j+7-(t%7))%7];
            fill.push_back((((e|(e<<14))>>(w%14))&3)<<(w+2));
        }
    }
};

template<class V>
__attribute__((always_inline)) inline void run(Search &s) {
    constexpr unsigned lanes=sizeof(V)/sizeof(U);
    const U size=s.out.size();
    for(U i=0;i<size;i+=lanes){
        U items[lanes];
        for(unsigned j=0;j<lanes;j++) items[j]=(i+j)<<2;
        V x;
        std::memcpy(&x,items,sizeof(x));
        for(U f:s.fill){
            V y=(x&s.mask)|f;
            x=(y>>2)^((y>>1)|y);
        }
        x=(x&s.mask)^s.base;
        std::memcpy(items,&x,sizeof(x));
        for(unsigned j=0;j<lanes;j++) {
            const U r=items[j];
            // 0 denotes no valid bit. Carry 1 sends true, 2 or 3 false.
            s.out[i+j]=r==1?2:(r==2||r==3?1:0);
        }
    }
}
void scalar(Search &s) {run<U>(s);}
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(Search &s) {run<V256>(s);}
__attribute__((target("avx512f"))) void avx512(Search &s) {run<V512>(s);}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif

int number(const char *p,int lo,int hi) {
    int v=0; const char *end=p+std::strlen(p);
    auto r=std::from_chars(p,end,v);
    if(r.ec!=std::errc{}||r.ptr!=end||v<lo||v>hi)
        throw std::invalid_argument("number out of range");
    return v;
}
} // namespace

int main(int argc,char **argv) try {
    if(argc!=4) throw std::invalid_argument("usage: diagonal_fast backend width[3..26] ticks[1..128]");
    std::string backend=argv[1];
    Search s(number(argv[2],3,26),number(argv[3],1,128));
    simd::select_backend(backend,scalar,avx2,avx512)(s);
    std::vector<Fields> codes(s.width*s.width);
    for(auto &f:codes)f.fill(simd::none);
    U count=0;
    Fields first; first.fill(simd::none);
    std::array<std::pair<int,int>,16> pos{};
    for(U z=0;z<s.out.size();z++){
        if(!s.out[z]) continue;
        ++count;
        for(int i=0;i<s.width;++i){
            U a=U(1)<<i;
            if((a&z)||!s.out[z|a])continue;
            for(int j=0;j<s.width;++j){
                U b=U(1)<<j;
                if(i==j||(b&z)||!s.out[z|b]||!s.out[z|a|b])continue;
                int op=(s.out[z]-1)+2*(s.out[z|a]-1)+4*(s.out[z|b]-1)+8*(s.out[z|a|b]-1);
                auto &f=codes[i*s.width+j];
                if(f[op]==simd::none) f[op]=z;
                if(first[op]==simd::none){first[op]=z;pos[op]={i,j};}
            }
        }
    }
    std::cout<<backend<<" "<<s.width<<" "<<s.ticks<<" "<<count<<"\n";
    int best=0;
    for(int i=0;i<s.width;i++)for(int j=i+1;j<s.width;j++){
        const auto &f=codes[i*s.width+j];
        int n=16-std::count(f.begin(),f.end(),simd::none);
        if(n>best){
            best=n;
            std::cout<<"shared "<<n<<" "<<i<<" "<<j;
            for(U v:f)std::cout<<" "<<(v==simd::none?-1:int(v));
            std::cout<<"\n";
        }
    }
    for(int k=0;k<16;k++) if(first[k]!=simd::none)
        std::cout<<"gate "<<k<<" "<<first[k]<<" "<<pos[k].first<<" "<<pos[k].second<<"\n";
    return 0;
} catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
