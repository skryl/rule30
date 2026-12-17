// Exhaust adjacent three-cell windows in the eastern header. Each bit of
// a word or vector is a separate Rule 30 orbit. The fixed western boundary
// is valid in a live lane up to and including its first 01.
#include "simd.hpp"
#include <array>
#include <iostream>

namespace {
using simd::U;
constexpr unsigned clock13=0x13d6, packet=0x0adb;
constexpr U approach=0x63e6e22f16ULL;
constexpr int arrival=130, lock_time=217, span=lock_time+11;
// WatchHeadCanalSafe.safe at phase (11+217)%13.
constexpr int locked[]={39,167,295,423,679,935,1063,1191,1319,1447,1703,1959};

template<class V>
__attribute__((always_inline)) inline void search(int n, unsigned char *out) {
    constexpr int width=sizeof(V)*8;
    constexpr int words=sizeof(V)/sizeof(U);
    std::array<int, 16> sites{};
    V row[span]{}, initial[span]{}, valid{};
    for (int j=0; j<16; ++j) sites[j]=41+j;
    int low=0;
    simd::initialize(initial,sites,low,valid);
    for (int i=0; i<41; ++i) if (approach >> i & 1) initial[i]=~V{};
    for (int base=0; base<(1<<n); base+=width) {
        std::memcpy(row,initial,sizeof(row));
        for (int i=low; i<n; ++i) if (base >> i & 1) row[41+i]=~V{};
        V live=valid, yes{}, no{};
        for (int t=0; t<=lock_time; ++t) {
            const bool west=clock13 >> ((11+t)%13) & 1;
            if (t==arrival) {
                yes=live;
                for (int i=0; i<16; ++i)
                    yes &= (packet >> i & 1) ? row[i] : ~row[i];
            }
            if (t==lock_time) {
                for (int z: locked) {
                    V hit=live;
                    for (int i=0; i<11; ++i) hit &= (z >> i & 1) ? row[i] : ~row[i];
                    no |= hit;
                }
                break;
            }
            if (!west) live &= ~row[0];
            V left=west ? ~V{} : V{};
            for (int i=0; i<span-t-1; ++i) {
                const V old=row[i];
                row[i]=left ^ (old | row[i+1]);
                left=old;
            }
        }
        U fires[words], sleeps[words];
        std::memcpy(fires,&yes,sizeof(yes));
        std::memcpy(sleeps,&no,sizeof(no));
        for (int j=0; j<width; ++j)
            out[base+j]=((fires[j/64] >> (j%64)) & 1) +
                        2*((sleeps[j/64] >> (j%64)) & 1);
    }
}

void scalar(int n, unsigned char *p) { search<U>(n,p); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
void avx2(int n, unsigned char *p) { search<simd::V256>(n,p); }
__attribute__((target("avx512f,popcnt")))
void avx512(int n, unsigned char *p) { search<simd::V512>(n,p); }
#else
auto avx2=scalar, avx512=scalar;
#endif
}

int main(int argc, char **argv) try {
    std::string backend=argc>1 ? argv[1] : "auto";
    const int n=argc>2 ? std::stoi(argv[2]) : 16;
    if (argc>3 || n<16 || n>23)
        throw std::invalid_argument("usage: repetition_search [auto|scalar|avx2|avx512] [16..23]");
    std::vector<unsigned char> out(1<<n);
    auto runner=simd::select_backend(backend,scalar,avx2,avx512);
    runner(n,out.data());
    int count=0;
    for (int i=0; i<=n-3; ++i) {
        for (int frame=0; frame<(1<<n); ++frame) {
            if ((frame>>i & 7) || out[frame]!=2) continue;
            bool ok=true;
            for (int v=1; v<8 && ok; ++v) {
                const int expected=(v==1 || v==2 || v==4) ? 2 : 1;
                ok=out[frame | v<<i]==expected;
            }
            if (!ok) continue;
            ++count;
            std::cout << "data=+" << (42+i) << "..+" << (44+i)
                      << " quiet=0x" << std::hex << frame << " send=0x"
                      << (frame | 7<<i) << std::dec << '\n';
        }
    }
    std::cout << backend << " checked " << out.size() << " headers, "
              << count << (count==1 ? " repetition code\n" : " repetition codes\n");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
