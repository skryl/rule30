// Search normalized high-residue words by matching two cursor paths.
// Build with g++ -std=c++17 -O3 -march=native tail_search.cpp -o /tmp/tail-search
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using Index = std::uint32_t;
using Pair = std::uint64_t;
constexpr int depth = 8;
constexpr Index size = 390625;  // 5^depth
constexpr Index missing = std::numeric_limits<Index>::max();
Index step[2][size][5];

Index encode(const string &s) {
    Index n = 0;
    for (char c : s) n = 5*n + (c-'0');
    return n;
}

string digits(Index n, int count) {
    string w(count, '0');
    while (count) {
        w[--count] += n%5;
        n /= 5;
    }
    return w;
}

Pair pack(Index a, Index b) {
    return (Pair(a)<<32) | b;
}

Pair signature(const string &a, const string &b) {
    return pack(encode(a.substr(1, depth)), encode(b.substr(1, depth)));
}

string drive(string history, string w) {
    string row;
    for (char &c : history) {
        int p = c-'0';
        row.clear();
        for (char d : w) {
            if (d == '3') {
                p = (p+1)%5;
            } else {
                int shift = d == '0' ? 0 : d == '2' ? 1 : 2;
                row += char('0'+(p+shift)%5);
                if (d == '4') row += char('0'+(p+3)%5);
            }
        }
        w.swap(row);
        c = char('0'+p);
    }
    return history;
}

void init() {
    for (Index i=0; i<size; ++i) {
        string s = digits(i, depth);
        for (int j=0; j<5; ++j) {
            Index y = encode(drive(s, string(1, char('0'+j))));
            step[0][i][j] = y;
            step[1][y][j] = i;
        }
    }
}

// Every normalized word has the desired cursor shift by adding trailing
// threes before the first sweep. On the second path its letters are all
// shifted by the difference of the two initial cursors.
struct Search {
    string name, a, b, c, d;
    int delta, left, right;
    Pair goal;
    Index mask;
    std::vector<Index> bucket, next;
    std::vector<Pair> keys;
    Pair probes = 0, hits = 0;

    Index hash(Pair x) const {
        // Bucket collisions are resolved by comparing the full signatures.
        x = (x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x = (x^(x>>27))*0x94d049bb133111ebULL;
        return Index((x^(x>>31))>>32) & mask;
    }

    void check(Index first, int n, Index second, int m) {
        ++probes;
        auto tail = digits(second, m);
        std::reverse(tail.begin(), tail.end());
        string w = digits(first, n)+tail;
        if (drive(a.substr(1), w) != c.substr(1)) return;
        string v = w;
        for (char &p : v) p = char('0'+(p-'0'+delta)%5);
        if (drive(b.substr(1), v) != d.substr(1)) return;
        ++hits;
        std::cout << "hit " << name << ' ' << w.size() << ' ' << w << '\n';
    }

    template<bool reverse>
    void walk(Pair state, int n, Index rank) {
        if constexpr (reverse) {
            for (Index i=bucket[hash(state)]; i!=missing; i=next[i])
                if (keys[i]==state) check(i,left,rank,n);
            if (n==right) return;
        } else {
            if (n==left) {
                Index pos = hash(state);
                next[rank] = bucket[pos];
                bucket[pos] = rank;
                keys[rank] = state;
                return;
            }
            if (state==goal) check(rank,n,0,0);
        }
        for (Index i=0; i<5; ++i) {
            Index x = step[reverse][state>>32][i];
            Index y = step[reverse][Index(state)][(i+delta)%5];
            walk<reverse>(pack(x,y), n+1, rank*5+i);
        }
    }

    void run(int limit) {
        for (const auto *s : {&a,&b,&c,&d})
            if (s->size()!=a.size() || s->size()<=depth ||
                s->find_first_not_of("01234")!=string::npos)
                throw std::invalid_argument("supply equal histories with at least nine digits");
        delta = (b[0]-a[0]+5)%5;
        if ((d[0]-c[0]+5)%5 == delta) {
            left = limit/2;
            right = limit-left;
            goal = signature(c,d);
            Index N=1, bins=1;
            for (int i=0; i<left; ++i) N*=5;
            while (bins<N) bins*=2;
            mask = bins-1;
            bucket.assign(bins, missing);
            next.resize(N);
            keys.resize(N);
            walk<false>(signature(a,b),0,0);
            walk<true>(goal,0,0);
        }
        std::cout << name << " mass<= " << limit << " candidates " << probes
                  << " hits " << hits << std::endl;
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        int limit = argc>1 ? std::stoi(argv[1]) : 20;
        if (limit<0 || limit>26)
            throw std::invalid_argument("half-word indices must fit in 32 bits (mass 0..26)");
        init();
        for (;;) {
            Search job;
            if (!(std::cin>>job.name)) break;
            if (!(std::cin>>job.a>>job.b>>job.c>>job.d))
                throw std::invalid_argument("expected name and four cursor histories");
            job.run(limit);
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
