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

    // Index 1 is the root. A complete subtree means that both choices
    // for its next bit and all their continuations already have witnesses.
    int trace(U input, const std::vector<unsigned char> &full, int leaves) {
        std::fill(row.begin(),row.end(),0);
        std::copy(body.begin(),body.end(),row.begin());
        row[header/64] |= input<<(header%64);
        row[header/64+1] = input>>(64-header%64);
        int length=header+64;
        int node=1;
        for (;;) {
            prepend((length+63)/64);
            length+=period;
            int words=(length+63)/64;
            step(row.data(),words,write_tick);
            node=2*node+int((row[tap/64]>>(tap%64))&1);
            if (full[node]) return 0;
            if (node>=leaves) return node;
            step(row.data(),words,period-write_tick);
        }
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc!=4) throw std::invalid_argument("usage: scanner_search BACKEND WIDTH COUNT");
    std::string backend=argv[1];
    U n=natural(argv[2]), count=natural(argv[3]);
    if (!n || n>22 || !count) throw std::invalid_argument("use 1 to 22 samples and a positive count");
    auto advance=simd::select_backend(backend,scalar,avx2,avx512);
#ifdef X86_DISPATCH
    if (backend=="avx512" && __builtin_cpu_supports("avx512vbmi2"))
        advance=funnels;
#endif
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
