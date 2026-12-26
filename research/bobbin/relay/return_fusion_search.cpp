// Search all 14-pair commands on the four simultaneous input records.
// Each SIMD bit is one candidate. The second bitmask marks unknown cells.
#include "../../../native/simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <string>
namespace {
using namespace simd;
constexpr int span=116,width=span+2;
constexpr int prep=100,end=156;
constexpr int ordinary[]={3,0,0,0,2},fast[]={3,0,2};
int first=14,last=14;
template<class V>
__attribute__((always_inline)) inline void beat(Cell<V>* row,V *mask) {
    for(int i=width-1;i>=2;--i)
        mask[i]=mask[i-2]&((mask[i-1]&mask[i])|(mask[i-1]&row[i-1].value)|(mask[i]&row[i].value));
    int n=width;
    shrink(row,n);
    for(int i=width-1;i>=2;--i) row[i].value=row[i-2].value;
}
template<class V>
__attribute__((always_inline)) inline int seek() {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    bool got[256]{};int total=0;
    for(int n=first;n<=last;n++){
        std::vector<int> pos(2*n);
        std::iota(pos.begin(),pos.end(),0);
        V cmd[60]{},valid;
        int low;
        initialize(cmd,pos,low,valid);
        int good=0;
        for(U base=0;base<(U(1)<<(2*n));base+=batch){
            for(int i=low;i<2*n;++i) cmd[i]=(base>>i)&1?~V{}:V{};
            V pass=valid, modes[8];
            for(int i=0;i<4;++i){
                int b=i/2,h=i%2;
                U record=(b?33484251:1651507)+(U(h)<<26);
                Cell<V> row[width]{};
                V mask[width]{};
                for(int j=0;j<27;++j) {
                    mask[j+2]=~V{};row[j+2].value=(record>>j)&1?~V{}:V{};
                }
                mask[0]=mask[1]=~V{};
                for(int t=-prep;t<n+end;++t){
                    if(t<0 || t>=n){
                       int a=t<0?ordinary[(t+prep)%5]:fast[(t-n)%3];
                       row[0].value=a&1?~V{}:V{};row[1].value=a&2?~V{}:V{};
                    }else{
                       row[0].value=cmd[2*t];row[1].value=cmd[2*t+1];
                    }
                    beat(row,mask);
                    if(t==n-1){
                        pass&=mask[5]&(~row[5].value);
                        if(empty_mask(pass))break;
                    }
                }
                if(empty_mask(pass))break;
                pass&=~row[5].value;
                for(int j=2;j<width;++j)pass&=mask[j];
                modes[i]=row[2+59].value;
                modes[4+i]=row[2+115].value;
                if(empty_mask(pass))break;
            }
            if(empty_mask(pass))continue;
            U masks[lanes],r[8][lanes];
            std::memcpy(masks,&pass,sizeof(V));
            std::memcpy(r,modes,sizeof(modes));
            for(int j=0;j<lanes;++j)while(masks[j]){
                const int k=__builtin_ctzll(masks[j]);
                masks[j]&=masks[j]-1;++good;
                int code=0;
                for(int t=0;t<8;++t)code|=((r[t][j]>>k)&1)<<t;
                if(got[code])continue;
                got[code]=true;++total;
                U word=base+64*j+k;
                std::cout<<(code&15)<<" "<<(code>>4)<<" ";
                for(int t=0;t<n;++t)std::cout<<((word>>(2*t))&3);
                std::cout<<" "<<n<<std::endl;
            }
        }
        std::cerr<<"length "<<n<<" valid "<<good<<" total "<<total<<std::endl;
    }
    return 0;
}
int scalar(){return seek<U>();}
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) int vector2(){return seek<V256>();}
__attribute__((target("avx512f"))) int vector512(){return seek<V512>();}
#else
constexpr auto vector2 = scalar, vector512 = scalar;
#endif
}
int main(int argc,char **argv){
    std::string name=argc>1?argv[1]:"auto";
    auto run=simd::select_backend(name,scalar,vector2,vector512);
    first=argc>2?std::stoi(argv[2]):14;
    last=argc>3?std::stoi(argv[3]):14;
    if(first<1 || last<first || last>29)return 2;
    std::cerr<<name<<'\n';
    return run();
}
