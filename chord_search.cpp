// Recover the two QuickStopChord installations from a 26-cell
// starting point. The heuristic ranks trajectories by how long
// they take to issue a signal or enter a closed set of misses.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>

namespace {
using namespace simd;
constexpr int words = 512;
using Seed = std::array<U, words>;
constexpr U base = 0x14b51d;
constexpr U mask = (1U<<21)-1;
constexpr int states = 1<<16;
std::array<bool, states> possible{};
std::array<int, 128> trigger{};

// State u records sites 21..36. Admit either value of site 37
// independently on every ordinary tick. This overapproximation
// prunes the search only. Every result has separate proof data.
void prepare() {
    for (int u=0; u<128; ++u) {
        U z = base | (U(u)<<21);
        for (int i=0; i<11; ++i)
            z = (2*z + ((0x1a>>i)&1)) ^ (z | (z>>1));
        U y = z & mask;
        trigger[u] = y==base ? 0 : y==0xb51d || y==0x10b51d ? 2 : 3;
    }
    std::vector<std::vector<int>> from(states);
    std::vector<int> active;
    constexpr U high = U(1)<<36;
    std::vector<U> row, next;
    for (int u=0; u<states; ++u) {
        if (trigger[u%128]) {
            possible[u] = true;
            active.push_back(u);
            continue;
        }
        row = {base | (U(u)<<21)};
        for (int t=0; t<11; ++t) {
            next.clear();
            for (U x : row) {
                U v = ((2*x+((0x1a>>t)&1)) ^ (x | (x>>1))) & (2*high-1);
                next.push_back(v);
                if (!(x & high)) next.push_back(v^high);
            }
            std::sort(next.begin(),next.end());
            next.erase(std::unique(next.begin(),next.end()),next.end());
            row.swap(next);
        }
        for (U v : row) from[v>>21].push_back(u);
    }
    for (size_t i=0; i<active.size(); ++i)
        for (int u : from[active[i]])
            if (!possible[u]) {
                possible[u] = true;
                active.push_back(u);
            }
}

struct Result { int wait, delay; };
using Eval = Result (*)(const Seed&, int);

// Follow the eastern strip in place, with site 0 in bit zero.
// Until the first launch, the western neighbor is 0x1a at period 11.
// The packed light cone always includes site 36 at each sample.
template<class V>
__attribute__((always_inline)) inline Result drive(const Seed &s, int cap) {
    constexpr int lanes = sizeof(V)/8;
    alignas(64) U rows[2][words+16]{};
    U *a=rows[0]+8, *b=rows[1]+8;
    int used=words;
    while (used>1 && !s[used-1]) --used;
    std::copy_n(s.data(),used,a);
    for (int k=0; k<cap; ++k) {
        int u = int((a[0]>>21)&65535);
        if (trigger[u%128] || !possible[u])
            return {k,trigger[u%128]};
        int limit = (11*(cap-k)+37+63)/64;
        for (int t=0; t<11; ++t) {
            a[-1] = U((0x1a>>t)&1)<<63;
            int stop = std::min(limit,used+1);
            for (int j=0; j<stop; j+=lanes) {
                V x,l,r;
                std::memcpy(&l,a+j-1,sizeof(V));
                std::memcpy(&x,a+j,sizeof(V));
                std::memcpy(&r,a+j+1,sizeof(V));
                V y = ((x<<1)|(l>>63)) ^ (x|(x>>1)|(r<<63));
                std::memcpy(b+j,&y,sizeof(V));
            }
            std::swap(a,b);
            if (used<limit && a[used]) ++used;
        }
    }
    return {cap,-1};
}

Result scalar(const Seed &s,int n) { return drive<U>(s,n); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) Result avx2(const Seed &s,int n) { return drive<V256>(s,n); }
__attribute__((target("avx512f"))) Result avx512(const Seed &s,int n) { return drive<V512>(s,n); }
#else
constexpr Eval avx2=scalar, avx512=scalar;
#endif

void flip(Seed &s, int bit) { s[bit/64] ^= U(1)<<(bit%64); }

// After the initial greedy search, allow lateral moves and occasional
// short backtracks. Each stage restarts the random stream for replay.
Seed grow(Eval eval, Seed s, int trials, int cap, bool greedy) {
    std::mt19937_64 rng(424242);
    Seed best=s;
    int score=eval(s,cap).wait, peak=score, stale=0;
    for (int i=0; i<trials && peak<cap; ++i) {
        int center = int(22+score*(greedy ? 2.5 : 2.85));
        Seed a=s;
        int edits=1+int(rng()%4);
        for (int j=0; j<edits; ++j) {
            int site = center+int(rng()%(2*center/3))-center/3;
            flip(a,std::max(21,site));
        }
        int y=eval(a,cap).wait;
        if (y>peak) {
            peak=y;
            best=a;
            stale=0;
        }
        if (y>score || (!greedy && ((y==score && rng()%4==0) ||
                                  (y>=score-40 && rng()%35==0)))) {
            s=a;
            score=y;
        }
        if (!greedy && ++stale>1400) {
            s=best;
            score=peak;
            stale=0;
        }
    }
    return best;
}

void show(Eval eval, const Seed &s, int sites) {
    auto score=eval(s,2700);
    // Drop physical site 0 for the Lean representation.
    int i=words-1;
    while (i>0 && !s[i]) --i;
    std::cout << score.wait << ' ' << score.delay << " 0x" << std::hex << (s[i]>>1);
    for (--i; i>=0; --i)
        std::cout << std::setw(16) << std::setfill('0') << ((s[i]>>1)|(s[i+1]<<63));
    std::cout << std::dec << '\n';
    std::map<int,std::pair<int,int>> found;
    Seed a=s;
    for (int j=21; j<=sites; ++j) {
        flip(a,j);
        auto r=eval(a,2700);
        flip(a,j);
        if (r.delay>0) found.emplace(r.wait+r.delay, std::make_pair(j,r.wait));
    }
    for (auto [d,v] : found)
        std::cout << v.first << ' ' << v.second << ' ' << d-v.second << '\n';
    std::cout << "end " << found.size() << std::endl;
}
} // namespace

int main(int argc,char **argv) try {
    if (argc>3) throw std::invalid_argument("usage: chord_search [backend] [stages]");
    std::string backend=argc>1 ? argv[1] : "auto";
    int stages=argc>2 ? std::stoi(argv[2]) : 3;
    if (stages<1 || stages>3) throw std::invalid_argument("use stages 1, 2 or 3");
    auto eval=select_backend(backend,scalar,avx2,avx512);
    std::cout << backend << std::endl;
    prepare();
    Seed seed{};
    seed[0]=0x434b51d;
    seed=grow(eval,seed,6000,2700,true);
    show(eval,seed,2000);
    if (stages>=2) {
        seed=grow(eval,seed,36000,1400,false);
        show(eval,seed,4000);
    }
    if (stages>=3) {
        seed=grow(eval,seed,85000,2000,false);
        show(eval,seed,5000);
    }
} catch (const std::exception &ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
