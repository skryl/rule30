// Search common-duration programs for all three live outputs at once.
#include "../../../native/simd.hpp"
#include <array>
#include <iostream>
#include <random>
#include <string>

namespace {
using namespace simd;
constexpr int date=44, launch=156;
constexpr int fast[]={3,0,2};
constexpr int limbs=104;
constexpr int height[] = {1700,6179};
using Line=std::array<U,limbs>;
using Codes=std::array<int,date>;
Line seeds[4], reference[8];
long long budget=1<<26;
int cur=0;
bool found[16]{};
std::mt19937_64 randomizer(2731);

void fill(Line& a,int len){
    std::string s;
    if(!(std::cin>>s)||int(s.size())<len)throw std::runtime_error("bad input");
    for(int i=0;i<len;++i)a[i/64]|=U(s[i]-'0')<<(i%64);
}

template<class V>
__attribute__((always_inline)) inline void move(U* x,int width,int cmd){
    constexpr int lanes=sizeof(V)/sizeof(U);
    x[-1]=U(cmd)<<62;
    for(int i=width-lanes;i>=0;i-=lanes){
        V old,west;
        std::memcpy(&old,x+i,sizeof(V));
        std::memcpy(&west,x+i-1,sizeof(V));
        V now=((old<<2)|(west>>62))^(old|(old<<1)|(west>>63));
        std::memcpy(x+i,&now,sizeof(V));
    }
}
// Recheck each surviving proposal through the third address. Each
// vector covers consecutive 64-cell limbs of a single packed orbit.
template<class V>
__attribute__((always_inline)) inline int classify(const Codes& cmd){
    int mask=0;
    alignas(64) U data[limbs+8], *x=data+8;
    for(int p=0;p<4;++p){
        const int c=p/2, d=p%2, top=height[c];
        const int n=c?104:32, t=c?8400:2400;
        std::memcpy(x,seeds[p].data(),n*8);
        for(int z:cmd)move<V>(x,n,z);
        for(int i=0;i<launch+t;++i)move<V>(x,n,fast[i%3]);
        const int e=(x[top/64]>>(top%64))&1;
        auto& v=reference[c+2*d+4*e];
        if(std::memcmp(x,v.data(),(top/64)*8)!=0)return -1;
        if((x[top/64]^v[top/64]) & ((U(2)<<(top%64))-1))return -1;
        mask|=(e<<p);
    }
    return mask;
}

template<class V>
__attribute__((always_inline)) inline int seek(){
    constexpr int lanes=sizeof(V)/sizeof(U);
    constexpr int batch=512, span=116;
    for(long long base=0;base<budget && cur<16;base+=batch){
        U cmd[2*date][8];
        V bits[2*date];
        int active=8+3*((base/batch)%5);
        for(int i=0;i<2*date;++i)for(U& x:cmd[i]){
            if(i/2<active)x=randomizer();
            else x=(fast[(i/2-active)%3]>>(i%2))&1?~U{}:U{};
        }
        // Groups of 512 keep trial order independent of the chosen backend.
        for(int part=0;part<8;part+=lanes){
            for(int j=0;j<2*date;++j)std::memcpy(bits+j,cmd[j]+part,sizeof(V));
            V ok=~V{};
            for(int p=0;p<4;++p){
                Cell<V> row[span+2]{};
                for(int j=0;j<span;++j)
                    row[j+2].value=(seeds[p][j/64]>>(j%64))&1?~V{}:V{};
                for(int t=0;t<date+launch;++t){
                    if(t<date){
                        row[0].value=bits[2*t];
                        row[1].value=bits[2*t+1];
                    }else{
                        const int z=fast[(t-date)%3];
                        row[0].value=(z&1)?~V{}:V{};
                        row[1].value=(z&2)?~V{}:V{};
                    }
                    int width=span+2;
                    shrink(row,width);
                    for(int j=span+1;j>=2;--j)row[j].value=row[j-2].value;
                }
                // The first two outputs must equal the two independent inputs.
                const auto& expected=reference[p/2+2*(p%2)];
                for(int j=0;j<span;++j){
                    V v=(expected[j/64]>>(j%64))&1?~V{}:V{};
                    ok&=~(row[j+2].value^v);
                }
                if(empty_mask(ok))break;
            }
            if(empty_mask(ok))continue;
            U masks[lanes];
            std::memcpy(masks,&ok,sizeof(V));
            for(int i=0;i<lanes;++i)while(masks[i]){
                int j=__builtin_ctzll(masks[i]);masks[i]&=masks[i]-1;
                Codes word;
                for(int t=0;t<date;++t)
                    word[t]=((cmd[2*t][part+i]>>j)&1) | ((cmd[2*t+1][part+i]>>j)&1)*2;
                int f=classify<V>(word);
                if(f<0||found[f])continue;
                found[f]=true;cur++;
                std::cout<<f<<' ';
                for(int a:word)std::cout<<a;
                std::cout<<std::endl;
            }
        }
    }
    std::cerr<<cur<<" distinct truth tables\n";
    return cur==16?0:1;
}
int scalar(){return seek<U>();}
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) int avx2(){return seek<V256>();}
__attribute__((target("avx512f"))) int avx512(){return seek<V512>();}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif
}
int main(int argc,char**argv){
    std::string name=argc>1?argv[1]:"auto";
    auto run=simd::select_backend(name,scalar,avx2,avx512);
    if(argc>2)budget=std::stoll(argv[2]);
    std::cerr<<name<<"\n";
    for(auto& a:seeds)fill(a,6180);
    for(int i=0;i<8;++i)fill(reference[i],height[i%2]+1);
    return run();
}
