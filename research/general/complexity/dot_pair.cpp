// Search a six-site moving register with any shielded command triple.
// States are simultaneous images of all four inputs in order a+2b.
// Only the east boundary of the register and the command need guards.
#include "../../../native/simd.hpp"
#include <array>
#include <iostream>
#include <queue>
#include <unordered_set>
#include <utility>

namespace {
using simd::U;
using Image = std::array<int,4>;
constexpr int letters[] = {1,2,3,4,5,7};
int step[8][64];

template<class V>
__attribute__((always_inline)) inline void transitions() {
    constexpr int lanes = sizeof(V)/sizeof(U);
    for (int d : letters) for (int j=0; j<64; j+=lanes) {
        U a[lanes];
        for (int i=0; i<lanes; ++i) a[i] = j+i+64*d;
        V x;
        std::memcpy(&x,a,sizeof(V));
        V y = (x>>3) ^ ((x | (x<<1)) & ~((x>>1) ^ (x>>2)));
        std::memcpy(a,&y,sizeof(V));
        for (int i=0; i<lanes; ++i) {
            int head = (j+i)&7;
            step[d][j+i] = head==0 || head==6 ? -1 : int(a[i]&63);
        }
    }
}
void scalar() { transitions<U>(); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2() { transitions<simd::V256>(); }
__attribute__((target("avx512f"))) void avx512() { transitions<simd::V512>(); }
#else
void avx2() { scalar(); }
void avx512() { scalar(); }
#endif

int key(const Image& x) {
    int r=0;
    for (int a : x) r=64*r+a;
    return r;
}
}

int main(int argc, char** argv) {
    std::string backend = argc>1 ? argv[1] : "auto";
    simd::select_backend(backend,scalar,avx2,avx512)();
    const Image init{12,13,28,29};
    std::queue<std::pair<Image,std::string>> q;
    std::unordered_set<int> seen{key(init)};
    std::array<std::string,256> best;
    q.emplace(init,"");
    int count=0;
    while (!q.empty()) {
        auto [x,s] = q.front();
        q.pop();
        for (int d : letters) {
            Image y{};
            bool ok=true, normal=true;
            int a=0,b=0;
            for (int j=0; j<4; ++j) {
                int r = step[d][x[j]];
                if (r<0) { ok=false; break; }
                y[j]=r;
                if ((r&46)!=12) normal=false;
                a |= (r&1)<<j;
                b |= ((r>>4)&1)<<j;
            }
            if (!ok) continue;
            auto t=s+char('0'+d);
            if (normal && best[16*b+a].empty()) {
                best[16*b+a]=t;
                ++count;
            }
            if (seen.insert(key(y)).second) q.emplace(y,t);
        }
    }
    std::cout << "images " << seen.size() << ", returned maps " << count << '\n';
    for (int a=0; a<16; ++a) {
        int b=__builtin_parity(unsigned(a)) ? 0 : 12;
        const auto& s=best[16*b+a];
        if (s.empty()) return 1;
        std::cout << a << ' ' << b << ' ' << s << '\n';
    }
}
