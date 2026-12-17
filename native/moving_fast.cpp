// Enumerate renewable two-cell registers moving two sites left per four
// ticks. The last site of the patch is a register bit. Every other bit of
// the prefix except the two data sites must return unchanged for all
// four possible right contexts.
#include "simd.hpp"
#include <algorithm>
#include <iostream>
#include <vector>

namespace {
using namespace simd;

constexpr U mask(int count) { return (U(1)<<count)-1; }
std::string bits(U word,int width) {
    std::string result;
    for(int i=width-1;i>=0;i--)result+=char('0'+((word>>i)&1));
    return result;
}
U repeat(U tail,int period,int n) {
    U x=0;
    for(int i=0;i<n;i+=period)x=(x<<period)|tail;
    return x&mask(n);
}
U advance(U x) {
    for(int t=0;t<4;t++)x=(x>>2)^((x>>1)|x);
    return x;
}
bool background(U tail,int n) {
    // One full period must survive the same four-tick advance.
    U z=repeat(tail,n,n+8);
    if((advance(z)&mask(n))!=((z>>2)&mask(n)))return false;
    for(int d=1;d<n;d++)if(((((tail<<n)|tail)>>d)&mask(n))==tail)return false;
    return true;
}

// High bits are on the left. The two low bits range over all unknown
// right continuations. Sites -2,-1 of the returned prefix must match
// the repeating tail; farther left only the background is visible.
template<class V>
__attribute__((always_inline)) inline void transitions(int w,U bg,U *out) {
    constexpr int lanes=sizeof(V)/sizeof(U);
    const U n=U(1)<<w,keep=mask(w+2);
    U src[lanes];
    for(int i=0;i<lanes;i++)src[i]=(bg<<w)|i;
    V v; std::memcpy(&v,src,sizeof(V));
    for(U i=0;i<n;i+=lanes){
        V result{},bad{};
        for(U ext=0;ext<4;ext++){
            V x=(v<<2)|ext;
            for(int t=0;t<4;t++)x=(x>>2)^((x>>1)|x);
            if(ext)bad|=x^result; else result=x;
        }
        U raw[lanes],diff[lanes];
        std::memcpy(raw,&result,sizeof(V));
        std::memcpy(diff,&bad,sizeof(V));
        for(int j=0;j<lanes;j++)out[i+j]=
            ((diff[j]&keep) || ((raw[j]>>w)&3)!=(bg&3)) ? n : raw[j]&(n-1);
        v+=U(lanes);
    }
}
void scalar(int w,U bg,U *out) {transitions<U>(w,bg,out);}
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(int w,U bg,U *out) {transitions<V256>(w,bg,out);}
__attribute__((target("avx512f,popcnt"))) void avx512(int w,U bg,U *out) {transitions<V512>(w,bg,out);}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif
} // namespace

int main(int argc,char **argv) try {
    if(argc!=4)throw std::invalid_argument("usage: moving_fast max_width max_period backend");
    int width=std::stoi(argv[1]),period=std::stoi(argv[2]);
    if(width<3||width>24||period<1||period>20)
        throw std::invalid_argument("expected width 3..24 and period 1..20");
    std::string name=argv[3];
    auto run=select_backend(name,scalar,avx2,avx512);
    std::cout<<"{\"backend\":\""<<name<<"\",\"hits\":[";
    bool comma=false;
    for(int k=1;k<=period;k++)for(U tail=0;tail<=mask(k);tail++){
        if(!background(tail,k))continue;
        U bg=repeat(tail,k,8);
        for(int w=3;w<=width;w++){
            const U n=U(1)<<w;
            std::vector<U> next(n);
            run(w,bg,next.data());
            for(U s=0;s<n;s++){
                if(next[s]==n)continue;
                for(int i=1;i<w;i++){
                    const U a=U(1)<<i,b=1;
                    if(s&(a|b))continue;
                    // Suppress copies padded with the left background.
                    if(i!=w-1&&(s>>(w-1))==(tail>>(k-1)))continue;
                    std::string image;
                    unsigned seen=0;
                    for(U x:{s,s|b,s|a,s|a|b}){
                        U y=next[x];
                        if((y&~(a|b))!=s)break;
                        unsigned dest=2*((y>>i)&1)+(y&1);
                        seen|=1u<<dest;
                        image+=char('0'+dest);
                    }
                    if(seen!=15)continue;
                    auto patch=bits(s,w);
                    patch[w-1-i]='X';patch[w-1]='Y';
                    if(comma)std::cout<<',';
                    comma=true;
                    std::cout<<"[\""<<bits(tail,k)<<"\",\""<<patch<<"\",\""<<image<<"\"]";
                }
            }
        }
    }
    std::cout<<"]}\n";
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
