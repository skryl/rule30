// Infer terminal histories instead of enumerating them. See BobbinLogicTailInfer.lean.
// g++ -std=c++17 -O3 -march=native tail_infer.cpp -o /tmp/infer
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__AVX2__) || defined(__AVX512F__)
#include <immintrin.h>
#endif

namespace {
using std::array;
using std::string;
using Bits = std::uint64_t;
using Index = std::uint32_t;

constexpr int depth = 8;
constexpr int states = 390625;  // 5^8
constexpr int choices = 156;   // 1 + 5 + 25 + 125 possible leading strings
constexpr int lanes = (5*choices+63)/64;
using Mask = array<Bits,lanes>;
Index previous[states][5];
unsigned viable[states];
std::vector<Mask> filter[5];

// In reverse mode the next output cursor and the current row uniquely
// determine the input cursor. The offspring are still emitted forward.
template<bool reverse>
int sweep(int cursor, string &row, string &temp) {
    int p = cursor;
    if constexpr (reverse) {
        p = (p+5-int(std::count(row.begin(), row.end(), '3')%5))%5;
    }
    int start = p;
    temp.clear();
    for (char c : row) {
        if (c=='3') {
            p = (p+1)%5;
        } else {
            int d = c=='0' ? 0 : c=='2' ? 1 : 2;
            temp += char('0'+(p+d)%5);
            if (c=='4') temp += char('0'+(p+3)%5);
        }
    }
    row.swap(temp);
    return reverse ? start : p;
}

bool preserves(const string &path) {
    string row = "2", temp;
    for (char c : path)
        if (sweep<false>(c-'0',row,temp)!=c-'0' || row.empty()) return false;
    return row=="22222";
}

Index encode(const string &s) {
    Index n = 0;
    for (char c : s) n = 5*n + (c-'0');
    return n;
}

void init() {
    string row, temp;
    // One transition prepends a single letter to the normalized seed.
    for (Index n=0; n<states; ++n) {
        array<int,depth> path;
        Index x = n;
        for (int j=depth-1; j>=0; --j) {
            path[j] = x%5;
            x /= 5;
        }
        for (int c=0; c<5; ++c) {
            row.assign(1, char('0'+c));
            Index next = 0;
            for (int q : path) next = 5*next + sweep<false>(q,row,temp);
            previous[next][c] = n;
            // At the first sweep 2 becomes p+1. Each of the next eight
            // sweeps must keep its cursor. The next row must be nonempty
            // with zero shift since the final answer is five twos.
            if (next==n && !row.empty() && std::count(row.begin(),row.end(),'3')%5==0)
                viable[n] |= 1u<<((c+4)%5);
        }
    }
}

// The three leftmost letters are optional. Reverse order is used here
// because the cursor just after the unknown word is fixed.
string leading(int index) {
    string w;
    while (index) {
        --index;
        w.insert(w.begin(), char('0'+index%5));
        index /= 5;
    }
    return w;
}

void prepare(int delta) {
    if (!filter[delta].empty()) return;
    auto &out = filter[delta];
    out.resize(states);
    for (int start=0; start<states; ++start) {
        Index index[choices];
        index[0] = start;
        for (int i=0; i<choices; ++i) {
            if (i) {
                // Append in the indexing tree of suffixes. The newly
                // attached digit is at the *left* of the word.
                int span = i<=5 ? 1 : i<=30 ? 5 : 25;
                int base = i<=5 ? 1 : i<=30 ? 6 : 31;
                int parent = i<=5 ? 0 : i<=30 ? 1 : 6;
                int c = (i-base)/span;
                index[i] = previous[index[parent+(i-base)%span]][(c+delta)%5];
            }
            unsigned yes = viable[index[i]];
            yes = ((yes>>delta) | (yes<<(5-delta))) & 31u;
            for (; yes; yes&=yes-1) {
                int bit = 5*i+__builtin_ctz(yes);
                out[start][bit/64] |= Bits(1)<<(bit%64);
            }
        }
    }
}

bool overlap(const Mask &a, const Mask &b) {
    static_assert(lanes==13);
#if defined(__AVX512F__)
    // The overlap of the two eight-lane reads stays inside each mask.
    auto hit = [&](int i) {
        return _mm512_test_epi64_mask(_mm512_loadu_si512(a.data()+i),
                                      _mm512_loadu_si512(b.data()+i));
    };
    return hit(0) || hit(lanes-8);
#elif defined(__AVX2__)
    for (int i=0; i<12; i+=4) {
        auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(a.data()+i));
        auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(b.data()+i));
        if (!_mm256_testz_si256(x,y)) return true;
    }
    return (a[12]&b[12])!=0;
#else
    for (int i=0; i<lanes; ++i) if (a[i]&b[i]) return true;
    return false;
#endif
}

struct Job {
    string name, e, f;
    int digit0, digit1, delta;
    string word, suffix;
    Bits probes = 0, hits = 0;

    static int test(const string &exit, int maxExtra, const string &w, string &path, unsigned roots) {
        path.resize(exit.size());
        string row = w, temp, pulse, scratch;
        // In most searches the prefix filters leave only one possible
        // initial cursor. Test its multiplication as each phase arrives.
        int forced = __builtin_popcount(roots)==1 ? __builtin_ctz(roots) : -1;
        if (forced>=0) pulse.assign(1, char('0'+(forced+1)%5));
        for (std::size_t i=1; i<exit.size(); ++i) {
            path[i] = char('0'+sweep<true>(exit[i]-'0',row,temp));
            if (row.empty() && !w.empty()) return -1;
            if (forced>=0 && (sweep<false>(path[i]-'0',pulse,scratch)!=path[i]-'0'
                              || pulse.empty())) return -1;
        }
        int p = sweep<true>(exit[0]-'0',row,temp);
        if (!(roots & (1u<<p))) return -1;
        path[0] = char('0'+p);
        if (row.size()<w.size() || row.size()>w.size()+maxExtra) return -1;
        std::size_t extra = row.size()-w.size();
        if (row.compare(extra,w.size(),w)!=0) return -1;
        for (std::size_t j=0; j<extra; ++j)
            if (row[j]!=char('0'+(p+1)%5)) return -1;
        bool valid = forced>=0 ? pulse=="22222" : preserves(path);
        return valid ? int(extra) : -1;
    }

    void verify(int i, unsigned roots=31) {
        ++probes;
        word = leading(i);
        word.append(suffix.rbegin(),suffix.rend());
        string a, b;
        int k = test(e,digit0,word,a,roots);
        if (k<0) return;
        string second = word;
        for (char &c : second) c = char('0'+(c-'0'+delta)%5);
        int l = test(f,digit1,second,b,1u<<((a[0]-'0'+delta)%5));
        if (l<0 || (b[0]-a[0]+5)%5!=delta) return;
        int displacement = (e[0]-a[0]+5)%5;
        for (char &c : word) c = char('0'+(c-a[0]+5)%5);
        ++hits;
        std::cout << "hit " << name << ' ' << displacement << ' '
                  << (word.empty() ? "-" : word) << ' ' << a << ' ' << k
                  << ' ' << b << ' ' << l << '\n';
    }

    void walk(Index x, Index y, int remaining) {
        if (remaining==3) {
            const auto &a=filter[0][x], &b=filter[delta][y];
            if (!overlap(a,b)) return;
            int last = -1;
            unsigned roots = 0;
            for (int i=0; i<lanes; ++i) {
                for (Bits found=a[i]&b[i]; found; found&=found-1) {
                    int bit = i*64+__builtin_ctzll(found);
                    int j = bit/5;
                    if (j!=last && roots) {
                        verify(last,roots);
                        roots = 0;
                    }
                    roots |= 1u<<(bit%5);
                    last=j;
                }
            }
            if (roots) verify(last,roots);
            return;
        }
        unsigned r = viable[y];
        unsigned roots = viable[x] & ((r>>delta) | (r<<(5-delta)));
        if (roots) verify(0,roots);
        for (int c=0; c<5; ++c) {
            suffix.push_back(char('0'+c));
            walk(previous[x][c], previous[y][(c+delta)%5], remaining-1);
            suffix.pop_back();
        }
    }

    void run(int limit) {
        if (e.size()<depth+1 || f.size()<depth+1 || digit0<0 || digit1<0 ||
            e.find_first_not_of("01234")!=string::npos ||
            f.find_first_not_of("01234")!=string::npos)
            throw std::invalid_argument("expected paths of length >=9 and nonnegative shares");
        delta = (f[0]-e[0]+5)%5;
        if (limit<=3) {
            int n = 1;
            for (int j=0; j<limit; ++j) n = 5*n+1;
            for (int j=0; j<n; ++j) verify(j);
        } else {
            static bool initialized = false;
            if (!initialized) { init(); initialized = true; }
            prepare(0);
            prepare(delta);
            walk(encode(e.substr(1,depth)),encode(f.substr(1,depth)),limit);
        }
        std::cout << name << " mass<= " << limit << " probes " << probes
                  << " hits " << hits << std::endl;
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        int limit = argc>1 ? std::stoi(argv[1]) : 10;
        if (limit<0 || limit>27) throw std::invalid_argument("mass must fit 64-bit counts");
        for (;;) {
            Job job;
            if (!(std::cin>>job.name)) break;
            if (!(std::cin>>job.e>>job.f>>job.digit0>>job.digit1))
                throw std::invalid_argument("expected name, two exit paths and two digit bounds");
            job.run(limit);
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
