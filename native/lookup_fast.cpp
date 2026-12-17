// Search small raw seeds for four independent bits that select all 16
// phases of the left-edge clock. Also replay 551,896 actual Rule 30 ticks
// on all 16 winning seeds and count the truth tables seen in each cycle.
#include "simd.hpp"
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr int width = 34861;
constexpr int start = 520 + 16*(width-401);
constexpr int words = (width+63)/64;
constexpr int sites[] = {3,4,9,14};
using Taps = std::array<unsigned char,32768>;
using Catalog = std::array<bool,65536>;

unsigned seed(unsigned u) {
    unsigned out=44227;
    for(int k=0;k<4;k++)out|=((u>>k)&1)<<sites[k];
    return out;
}

// Each lane holds a separate seed. In that lane, bit j is at position
// j-t at time t. Nothing to the right of the retained prefix can affect it.
template<class V>
__attribute__((always_inline)) inline void advance(Cell<V>* row,int count,int ticks) {
    for(int t=0;t<ticks;t++){
        V prev{};
        for(int i=0;i<count;i++){
            V x=row[i].value;
            V a=(x<<1)|(prev>>63);
            V b=(x<<2)|(prev>>62);
            row[i].value=b^(a|x);
            prev=x;
        }
    }
}

template<class V>
__attribute__((always_inline)) inline void run(Taps* probes, Catalog* tables) {
    constexpr int lanes=sizeof(V)/sizeof(U);
    using Rows=std::array<Cell<V>,words>;
    auto raw=[](const Rows& row,int site,int lane){
        U part[lanes];
        std::memcpy(part,&row[site/64].value,sizeof(V));
        return unsigned(part[lane]>>(site%64))&1;
    };
    if(probes){
        Rows row{};
        for(int base=0;base<32768;base+=lanes){
            U first[lanes];
            for(int i=0;i<lanes;i++)first[i]=2*(base+i)+1;
            std::memcpy(&row[0].value,first,sizeof(V));
            for(int k=1;k<7;k++)row[k].value=V{};
            advance(row.data(),7,520);
            for(int i=0;i<lanes;i++)
                (*probes)[base+i]=raw(row,3,i)+2*raw(row,8,i)+4*raw(row,29,i)+8*raw(row,400,i);
        }
    }
    if(!tables)return;
    std::array<Rows,16/lanes> bank{};
    for(int g=0;g<16/lanes;g++){
        U first[lanes];
        for(int i=0;i<lanes;i++)first[i]=seed(g*lanes+i);
        std::memcpy(&bank[g][0].value,first,sizeof(V));
        advance(bank[g].data(),words,start);
    }
    auto period_start=bank;
    for(int r=0;r<16;r++){
        for(int j=0;j<width;j++){
            unsigned mask=0;
            for(int g=0;g<16/lanes;g++)for(int i=0;i<lanes;i++)
                mask|=raw(bank[g],j,i)<<(g*lanes+i);
            (*tables)[mask]=true;
        }
        for(auto& row:bank)advance(row.data(),words,1);
    }
    for(int g=0;g<16/lanes;g++)for(int j=0;j<width;j++)for(int i=0;i<lanes;i++){
        if(raw(bank[g],j,i)!=raw(period_start[g],j,i))
            throw std::runtime_error("prefix did not repeat");
    }
}

void scalar(Taps* t,Catalog* c){run<U>(t,c);}
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(Taps* t,Catalog* c){run<V256>(t,c);}
__attribute__((target("avx512f,popcnt"))) void avx512(Taps* t,Catalog* c){run<V512>(t,c);}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif

// Necessary bounds a<=3 and b<=8 follow from the direction of the cone.
// We search odd 16-bit patches with four raw, independently writable bits.
void search(const Taps& taps){
    int hits=0;
    for(int a=1;a<=3;a++)for(int b=a+1;b<=8;b++)
    for(int c=b+1;c<15;c++)for(int d=c+1;d<16;d++){
        int digits[16];
        for(int u=0;u<16;u++)
            digits[u]=((u&1)<<a)|(((u>>1)&1)<<b)|(((u>>2)&1)<<c)|(((u>>3)&1)<<d);
        int free=65534^digits[15];
        for(int base=free;;base=(base-1)&free){
            unsigned seen=0;
            for(int u:digits){
                unsigned bit=1u<<taps[(base|u)>>1];
                if(seen&bit)break;
                seen|=bit;
            }
            if(seen==65535){
                std::cout<<"fixed="<<base+1<<" sites="<<a<<","<<b<<","<<c<<","<<d<<"\n";
                hits++;
            }
            if(!base)break;
        }
    }
    std::cout<<"phase candidates="<<hits<<"\n";
}
} // namespace

int main(int argc,char**argv) try {
    std::string mode=argc>1 ? argv[1] : "search";
    std::string backend=argc>2 ? argv[2] : "auto";
    if(argc>3 || (mode!="search" && mode!="replay"))
        throw std::invalid_argument("usage: lookup_fast [search|replay] [auto|scalar|avx2|avx512]");
    auto runner=select_backend(backend,scalar,avx2,avx512);
    std::cout<<"backend="<<backend<<"\n";
    if(mode=="search"){
        Taps probes{};
        runner(&probes,nullptr);
        search(probes);
    }else{
        Catalog tables{};
        runner(nullptr,&tables);
        int count=0;
        for(bool seen:tables)count+=seen;
        std::cout<<"tables="<<count<<" period=16 first_tick="<<start<<" width="<<width<<"\n";
        if(count!=65536)return 1;
    }
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
