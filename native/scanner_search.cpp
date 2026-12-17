// Search the fixed Compass scanner in increasing order of input word.
// The measured bit is part of the computed row. No output is supplied.
// Input is the fixed controller and 202-site header, both low bit first.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>

namespace {
using namespace simd;

constexpr int period = 2634;
constexpr int header = 202;
constexpr int write_tick = 953;
constexpr int tap = period + 296 - write_tick;
using Step = void (*)(U *, int, int);

template<class V>
__attribute__((always_inline)) inline void advance(U *row, int words, int ticks) {
    constexpr int lanes = sizeof(V)/sizeof(U);
    for (int t = 0; t < ticks; ++t) {
        for (int i = 0; i < words; i += lanes) {
            V x, y;
            std::memcpy(&x, row+i, sizeof(V));
            std::memcpy(&y, row+i+1, sizeof(V));
            V v = x ^ ((x >> 1) | (y << 63) | (x >> 2) | (y << 62));
            std::memcpy(row+i, &v, sizeof(V));
        }
    }
}

void scalar(U *x, int n, int t) { advance<U>(x,n,t); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(U *x, int n, int t) { advance<V256>(x,n,t); }
__attribute__((target("avx512f"))) void avx512(U *x, int n, int t) { advance<V512>(x,n,t); }
__attribute__((target("avx512f,avx512vbmi2")))
void funnels(U *row, int words, int ticks) {
    for (int t = 0; t < ticks; ++t) {
        for (int i = 0; i < words; i += 8) {
            auto x = _mm512_loadu_si512(row+i);
            auto y = _mm512_loadu_si512(row+i+1);
            auto a = _mm512_shrdi_epi64(x,y,1), b = _mm512_shrdi_epi64(x,y,2);
            _mm512_storeu_si512(row+i, _mm512_ternarylogic_epi64(x,a,b,0x1e));
        }
    }
}
#else
constexpr auto avx2=scalar, avx512=scalar;
#endif

U natural(const char *s) {
    U n;
    auto end = s+std::strlen(s);
    auto r = std::from_chars(s, end, n);
    if (r.ec!=std::errc{} || r.ptr!=end) throw std::invalid_argument("invalid number");
    return n;
}

struct Scanner {
    std::array<U, period/64+1> control{};
    std::array<U, header/64+1> body{};
    std::vector<U> row;
    Step step;

    Scanner(int visits, Step op) : row((header+64+period*visits+63)/64+8), step(op) {
        std::string c, b;
        auto load = [](const std::string &bits, int n, U *x) {
            if (int(bits.size())!=n || bits.find_first_not_of("01")!=std::string::npos)
                throw std::invalid_argument("bad controller or header");
            for (int i=0; i<n; ++i) x[i/64] |= U(bits[i]-'0') << (i%64);
        };
        std::cin >> c >> b;
        load(c,period,control.data());
        load(b,header,body.data());
    }

    void prepend(int words) {
        constexpr int whole=period/64, shift=period%64;
        for (int i=words-1; i>0; --i)
            row[i+whole] = (row[i]<<shift) | (row[i-1]>>(64-shift));
        row[whole] = (row[0]<<shift) | control[whole];
        std::copy_n(control.begin(),whole,row.begin());
    }

    void load_input(U input) {
        std::fill(row.begin(),row.end(),0);
        std::copy(body.begin(),body.end(),row.begin());
        row[header/64] |= input<<(header%64);
        row[header/64+1] = input>>(64-header%64);
    }

    static int words(int pass) { return (header+64+pass*period+63)/64; }

    int sample(int pass) {
        prepend(words(pass-1));
        step(row.data(),words(pass),write_tick);
        return int((row[tap/64]>>(tap%64))&1);
    }

    // Index 1 is the root. A complete subtree means that both choices
    // for its next bit and all their continuations already have witnesses.
    int trace(U input, const std::vector<unsigned char> &full, int leaves) {
        load_input(input);
        int node=1;
        for (int pass=1; ; ++pass) {
            node=2*node+sample(pass);
            if (full[node]) return 0;
            if (node>=leaves) return node;
            step(row.data(),words(pass),period-write_tick);
        }
    }
};

// Five commands. Set A, set B, sample or invert, set C, sample.
// Share each common trajectory up through the next sample time.
// Both values of the intermediate result must feed the second gate.
struct Chain : Scanner {
    using State = std::vector<U>;
    State root, middle, after_gate;
    std::array<State,4> first;

    explicit Chain(Step op): Scanner(5,op) {}

    int branch(const State &before, int pass, bool replace, int value) {
        row=before;
        // Write.Command.tag in Rule30/CompassStore.lean. Replacement
        // also complements the adjacent bit. Sampling leaves it alone.
        U mask=U(1)<<(tap%64);
        if (replace) row[tap/64]^=mask<<1;
        if (bool(row[tap/64]&mask)!=bool(value)) row[tap/64]^=mask;
        step(row.data(),words(pass),period-write_tick);
        return sample(pass+1);
    }

    bool matches(U seed, int gate, int following) {
        load_input(seed);
        sample(1);
        root=row;
        for (int a : {1,0}) {
            branch(root,1,true,a);
            middle=row;
            for (int b : {1,0}) {
                int k=2*a+b;
                if (branch(middle,2,true,b)!=((gate>>k)&1)) return false;
                first[k]=row;
            }
        }
        for (int k=3; k>=0; --k) {
            for (int v : {1,0}) {
                branch(first[k],3,false,v);
                after_gate=row;
                for (int c : {1,0}) {
                    int y=branch(after_gate,4,true,c);
                    if (y!=((following>>(2*v+c))&1)) return false;
                }
            }
        }
        return true;
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc!=4 && argc!=6) throw std::invalid_argument(
        "usage: scanner_search BACKEND WIDTH COUNT or BACKEND FIRST SECOND START STOP");
    std::string backend=argv[1];
    auto advance=simd::select_backend(backend,scalar,avx2,avx512);
#ifdef X86_DISPATCH
    if (backend=="avx512" && __builtin_cpu_supports("avx512vbmi2"))
        advance=funnels;
#endif
    if (argc==6) {
        U gate=natural(argv[2]), following=natural(argv[3]);
        U start=natural(argv[4]), stop=natural(argv[5]);
        if (gate>15 || following>15 || stop<=start)
            throw std::invalid_argument("use two four-bit gate numbers and a nonempty interval");
        Chain chain(advance);
        for (U input=start; input<stop; ++input) {
            if (chain.matches(input,int(gate),int(following))) {
                std::cout << backend << ' ' << input << '\n';
                return 0;
            }
        }
        std::cout << backend << " none\n";
        return 0;
    }
    U n=natural(argv[2]), count=natural(argv[3]);
    if (!n || n>22 || !count) throw std::invalid_argument("use 1 to 22 samples and a positive count");
    int leaves=1<<n;
    std::vector<unsigned char> full(2*leaves);
    std::vector<U> found(leaves,simd::none);
    Scanner scanner(int(n),advance);
    U tested=0;
    while (tested<count && !full[1]) {
        int node=scanner.trace(tested,full,leaves);
        if (node) {
            found[node-leaves]=tested;
            full[node]=1;
            while (node>1 && full[node^1]) {
                node/=2;
                full[node]=1;
            }
        }
        ++tested;
    }
    std::cout << backend << ' ' << tested << '\n';
    for (int i=0; i<leaves; ++i)
        if (found[i]!=simd::none) std::cout << i << ' ' << found[i] << '\n';
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
