// Receiver search in the +1 frame. Pass stdout to hidden_tile_holly_receiver.py.
// c++ -std=c++20 -O3 -march=native native/hidden_tile_holly_receiver.cpp -o receiver
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

namespace {
using Word = std::uint64_t;
using Mask = std::uint32_t;
constexpr int cases = 16;
#ifndef HOLLY_TRACE_BLOCKS
#define HOLLY_TRACE_BLOCKS 16
#endif
constexpr int blocks = HOLLY_TRACE_BLOCKS;
constexpr int ticks = blocks * 64;
constexpr int maxWidth = 2048;
constexpr int horizon = 24;
constexpr int phase(int j) {
    // Period 101. The low bit corresponds to site 0.
    constexpr __uint128_t stock = __uint128_t(8636651966305739002ULL) *
                                  100000000000ULL + 75863889223ULL;
    return int((stock >> ((j % 101 + 101) % 101)) & 1);
}

struct Options {
    int beam, depth, seed, spread, gapWeight, noise, startWeight;
    int n = 0;
    std::array<int, cases> delay{};
    std::string prefix;
};

// A prefix ending with the two bits a, followed by any five-bit suffix
// in m. Calculate how many extra sites the next row still certifies,
// and the allowed suffixes at the new cut. See HollyNineEdge.lean.
struct Edge { int state, keep; };
using Table = std::vector<std::array<Edge, 4>>;
Table makeTable() {
    std::vector<Mask> masks{~Mask(0)};
    std::unordered_map<Mask, int> ids{{masks[0], 0}};
    Table result;
    for (size_t i = 0; i < masks.size(); ++i) {
        std::array<Edge, 4> row{};
        for (unsigned a = 0; a < 4; ++a) {
            unsigned diff = 0, first = 0;
            Mask outputs = 0, next = 0;
            for (Mask m = masks[i]; m; m &= m - 1) {
                unsigned z = (std::countr_zero(m) << 2) | a;
                unsigned p = (z ^ ((z >> 1) | (z >> 2))) & 31;
                if (!outputs) first = p;
                outputs |= Mask(1) << p;
                diff |= first ^ p;
            }
            int keep = std::min(5, std::countr_zero(diff));
            for (; outputs; outputs &= outputs - 1)
                for (int u = 0; u < (1 << keep); ++u)
                    next |= Mask(1) << ((std::countr_zero(outputs) >> keep) |
                                         (u << (5 - keep)));
            auto [it, fresh] = ids.emplace(next, int(masks.size()));
            if (fresh) masks.push_back(next);
            row[a] = {it->second, keep};
        }
        result.push_back(row);
    }
    return result;
}
const Table table = makeTable();

struct alignas(64) Traces {
    Word data[blocks][cases]{};
    int bit(int i, int t) const { return (data[t / 64][i] >> (t % 64)) & 1; }
    void set(int i, int t) { data[t / 64][i] |= Word(1) << (t % 64); }

    // For each row a(t) one site to the west, a(t+1)=a(t) XOR (b(t) OR c(t)).
    // A prefix XOR propagates this recurrence through 64 times at once.
    void precede(const Traces& b, const Traces& c, int value) {
#ifdef __AVX512F__
        for (int lane = 0; lane < cases; lane += 8) {
            __m512i carry = _mm512_set1_epi64(-value);
            for (int j = 0; j < blocks; ++j) {
                auto x = _mm512_or_si512(_mm512_load_si512(b.data[j]+lane),
                                         _mm512_load_si512(c.data[j]+lane));
                x ^= _mm512_slli_epi64(x, 1);
                x ^= _mm512_slli_epi64(x, 2);
                x ^= _mm512_slli_epi64(x, 4);
                x ^= _mm512_slli_epi64(x, 8);
                x ^= _mm512_slli_epi64(x, 16);
                x ^= _mm512_slli_epi64(x, 32);
                _mm512_store_si512(data[j]+lane, carry ^ _mm512_slli_epi64(x, 1));
                carry ^= _mm512_srai_epi64(x, 63);
            }
        }
#else
        for (int i = 0; i < cases; ++i) {
            Word carry = Word(0) - value;
            for (int j = 0; j < blocks; ++j) {
                Word x = b.data[j][i] | c.data[j][i];
                for (int n = 1; n < 64; n *= 2) x ^= x << n;
                data[j][i] = carry ^ (x << 1);
                carry ^= Word(0) - (x >> 63);
            }
        }
#endif
    }
};

struct Score {
    int value, lo, hi, limit, gap;
};

struct Node {
    Traces x, y;
    int time[cases]{}, width[cases]{}, state[cases]{};
    std::array<Word, maxWidth/64> bits{};
    int n = 0;

    void init(const Options& opt) {
        for (int i = 0; i < opt.n; ++i) {
            const int m = opt.delay[i], start = 9*m;
            Word z[2*blocks+1]{};
            for (int j = 0; j < (2*blocks+1)*64; ++j)
                z[j / 64] |= Word(phase(93+j)) << (j % 64);
            int w = 2*m+2, edge = 0;
            for (int t = 0; t < ticks; ++t) {
                if (t == start) z[2*m/64] ^= Word(1) << (2*m%64);
                if (z[0] & 1) x.set(i,t);
                if (z[0] & 2) y.set(i,t);
                if (t >= start && w >= 2) {
                    int k = w-2;
                    int a = ((z[k/64] >> (k%64)) & 1) |
                            (((z[(k+1)/64] >> ((k+1)%64)) & 1) << 1);
                    auto e = table[edge][a];
                    w += e.keep-2;
                    edge = e.state;
                    time[i] = t+1;
                    width[i] = w;
                    state[i] = edge;
                }
                for (int j = 0; j < 2*blocks; ++j)
                    z[j] ^= ((z[j]>>1) | (z[j+1]<<63)) |
                            ((z[j]>>2) | (z[j+1]<<62));
            }
        }
    }

    void grow(const Node& src, int value, const Options& opt) {
        x.precede(src.x, src.y, value);
        y = src.x;
        for (int i = 0; i < opt.n; ++i) {
            int t = src.time[i], w = src.width[i]+1, e = src.state[i];
            while (w >= 2 && t < ticks) {
                int a = w == 2 ? x.bit(i,t)+2*y.bit(i,t)
                               : y.bit(i,t)+2*src.y.bit(i,t);
                auto edge = table[e][a];
                w += edge.keep-2;
                e = edge.state;
                ++t;
                // Only three traces are cached. It is safe to forget any extra bits.
                if (w > 3) { w = 3; e = 0; }
            }
            time[i] = t; width[i] = w; state[i] = e;
        }
        n = src.n+1;
        bits = src.bits;
        bits[src.n/64] |= Word(value) << (src.n%64);
    }

    Score score(const Options& opt) const {
        int lo = ticks, hi = 0, gap = ticks, limit = ticks;
        int latest[cases]{};
        int first = 0;
        for (; first < blocks; ++first) {
            bool same = true;
            for (int i = 1; i < opt.n; ++i)
                same &= x.data[first][i] == x.data[first][0];
            if (!same) break;
        }
        for (int i = 0; i < opt.n; ++i) for (int j = 0; j < i; ++j) {
            int k = first;
            while (k < blocks && x.data[k][i] == x.data[k][j]) ++k;
            int t = k == blocks ? ticks :
                64*k + std::countr_zero(x.data[k][i] ^ x.data[k][j]);
            lo = std::min(lo, t);
            hi = std::max(hi, t);
            latest[i] = std::max(latest[i], t);
            latest[j] = std::max(latest[j], t);
        }
        int sum = 0, penalty = 0;
        for (int i = 0; i < opt.n; ++i) {
            int q = time[i] - latest[i];
            limit = std::min(limit, time[i]);
            gap = std::min(gap, q);
            sum += std::min(horizon, q);
            if (q < 0) penalty += q*q;
        }
        int sc = opt.gapWeight*std::min(gap,horizon) + 12*sum +
            18*std::min(limit-hi,horizon) - opt.spread*(hi-lo) -
            2*penalty + opt.startWeight*lo;
        return {sc,lo,hi,limit,gap};
    }

    void show(Score s) const {
        std::cout << n << ' ' << s.lo << ' ' << s.hi << ' ' << s.limit
                  << ' ' << s.gap << " 0x";
        // Face bit 0 is the westernmost site. The last added bit goes there.
        int val = 0;
        for (int i = 0; i < n; ++i) {
            val = val*2 + ((bits[i/64] >> (i%64)) & 1);
            if ((n-i)%4 == 1) {
                std::cout << "0123456789abcdef"[val];
                val = 0;
            }
        }
        std::cout << '\n';
    }
};

void search(const Options& opt) {
    std::mt19937 rng(opt.seed);
    std::vector<Node> frontier(opt.beam), children(2*opt.beam);
    frontier[0].init(opt);
    int count = 1, best = std::numeric_limits<int>::min();
    for (int i = 0; i < opt.depth; ++i) {
        std::vector<std::pair<int,int>> ranks;
        for (int j = 0; j < count; ++j) for (int k = 0; k < 2; ++k) {
            if (i < 2 && k != phase(92-i)) continue;
            if (i < int(opt.prefix.size()) && k != opt.prefix[i]-'0') continue;
            int id = 2*j+k;
            auto& node = children[id];
            node.grow(frontier[j], k, opt);
            auto score = node.score(opt);
            ranks.emplace_back(score.value+int(rng()%opt.noise), id);
            if (score.value > best ||
                (j == 0 && score.limit >= score.lo+18 && score.hi-score.lo <= 12)) {
                best = std::max(best, score.value);
                node.show(score);
            }
        }
        if (ranks.empty()) throw std::runtime_error("prefix conflicts with stock");
        count = std::min(opt.beam, int(ranks.size()));
        std::nth_element(ranks.begin(), ranks.begin()+count-1, ranks.end(), std::greater<>());
        for (int j = 0; j < count; ++j) frontier[j] = children[ranks[j].second];
    }
    frontier[0].show(frontier[0].score(opt));
}
int number(const std::string& s, int lo, int hi) {
    size_t pos = 0;
    int n = std::stoi(s, &pos);
    if (pos != s.size() || n < lo || n > hi) throw std::invalid_argument("bad number: "+s);
    return n;
}
} // namespace

int main(int argc, char** argv) {
    if (argc < 10 || argc > 8+cases) {
        std::cerr << "usage: receiver beam depth seed spread gap noise start delay0 delay1 ...\n";
        return 2;
    }
    try {
        Options opt{
            number(argv[1],1,65536), number(argv[2],2,maxWidth),
            number(argv[3],0,2147483647), number(argv[4],0,10000),
            number(argv[5],0,10000), number(argv[6],1,10000000),
            number(argv[7],-10000,10000), 0, {}, {}
        };
        for (int i = 8; i < argc; ++i) {
            int m = number(argv[i],0,(ticks-1)/9);
            if (std::find(opt.delay.begin(), opt.delay.begin()+opt.n, m)
                != opt.delay.begin()+opt.n) throw std::invalid_argument("duplicate delay");
            opt.delay[opt.n++] = m;
        }
        if (const char* bits = std::getenv("HOLLY_PREFIX")) {
            opt.prefix = bits;
            if (opt.prefix.size() > size_t(opt.depth) ||
                opt.prefix.find_first_not_of("01") != std::string::npos)
                throw std::invalid_argument("bad HOLLY_PREFIX");
        }
        search(opt);
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 2;
    }
}
