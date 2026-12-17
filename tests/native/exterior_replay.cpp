// Cross-check with full light cones, no moving-column evolution in the search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <immintrin.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using W = uint64_t;
using V = uint64_t __attribute__((vector_size(64)));
// Fixed after parsing, before entering the parallel loop.
int width, short_tail, long_tail, t1, t2;
bool exact;
W mask(int n) { return (W(1) << n) - 1; }
// Directly evolve each representative on its finite cone. Interleave
// the first output bit and the OR of the first two bits at every tick.
W signature(W tail, int size) {
    W sig = 0;
    tail &= mask(size);
    for (int j = 0; j < size; j += 2) {
        sig |= (tail & 1) << j;
        if (j + 1 < size) sig |= W((tail & 3) != 0) << (j + 1);
        tail = tail ^ ((tail >> 1) | (tail >> 2));
    }
    return sig;
}
struct Entry {
    W example = 0, count = 0;
};
std::map<W, Entry> classes(int n) {
    std::map<W, Entry> m;
    m[0].count = 1;
    for (int i = 1; i <= n; i++) {
        std::map<W, Entry> next;
        for (auto &v : m)
            for (int b = 0; b < 2; b++) {
                W w = 2 * v.second.example + b;
                auto &e = next[signature(w, i)];
                e.example = w;
                e.count += v.second.count;
            }
        next.swap(m);
    }
    return m;
}
alignas(64) V init[9];
void setup() {
    for (int k = 0; k < 9; k++)
        for (int j = 0; j < 512; j++) init[k][j >> 6] |= W((j >> k) & 1) << (j % 64);
}
inline V bit(W v, int k) { return V{} - ((v >> k) & 1); }
inline bool empty(V x) { return !_mm512_test_epi64_mask((__m512i)x, (__m512i)x); }
struct Table {
    V samples[40][4];
    int label[40], len = 0;
    inline V add(V live, int s, V *data) {
        for (int i = 0; i < len; i++)
            if (exact || label[i] != s) {
                V diff{};
                for (int j = 0; j < width; j++) diff |= data[j] ^ samples[i][j];
                live &= label[i] == s ? ~diff : diff;
            }
        for (int j = 0; j < width; j++) samples[len][j] = data[j];
        label[len++] = s;
        return live;
    }
    inline void known(int s, W word) {
        for (int j = 0; j < width; j++) samples[len][j] = bit(word, j);
        label[len++] = s;
    }
};
// The low nine free left bits index the 512 independent lanes. Higher
// ones select the batch. The first stage fixes none of the left bits.
// In stage two the near t1 bits are known from the first stage.
inline void cone(V *row, int t, int out, int base, int fixed, W left, W word, int n, W right) {
    int count = 2 * t + out;
    for (int j = 0; j < t; j++) {
        int f = j - fixed;
        row[t - j - 1] = f < 0 ? bit(left, j) : f < 9 ? init[f] : bit(base, f);
    }
    for (int j = 0; j < n; j++) row[t + j] = bit(word, j);
    for (int j = 0; j < t + out - n; j++) row[t + n + j] = bit(right, j);
    for (int j = 0; j < t; j++) {
        count -= 2;
        for (int i = 0; i < count; i++) row[i] ^= row[i + 1] | row[i + 2];
    }
}
using namespace std;
const char *words[6] = {"..$", "10$", "....$", "..01$", "10..$", "1001$"};
int label(char s) { return s == '$' ? 2 : s == '.' ? 3 : s - '0'; }
struct Experiment {
    Entry first;
    vector<Entry> tails;
};
// Used only for the archived zero-match grids. Check overflow explicitly.
struct Counts {
    W one = 0, two = 0, partial = 0, combined = 0;
};
// Broadcast one survivor's dictionary, then enumerate *all* completions
// of its left cone, even if an exact output could force some of them.
void second(const Experiment &g, const W data[2], W e, const Table &initial, int lane, int k, int left,
            Counts &result) {
    V row[68]; // 5*width + 2*t2
    Table tab;
    for (int a = 0; a < initial.len; ++a) {
        for (int b = 0; b < width; ++b) tab.samples[a][b] = bit(initial.samples[a][b][lane], k);
        tab.label[a] = initial.label[a];
    }
    int limit = 1 << (t2 - t1);
    for (const auto &entry : g.tails) {
        for (int extra = 0; extra < limit; extra += 512) {
            tab.len = initial.len;
            V good = ~V{};
            for (int w = 0; w < 4; ++w) {
                W in = data[w >> 1] | (data[w % 2] << width) | (e << (2 * width));
                cone(row, t2, 5 * width, extra, t1, left, in, 3 * width, entry.example);
                for (int j = 4; j >= 0; --j) {
                    good = tab.add(good, label(words[w + 2][j]), row + j * width);
                    if (empty(good)) break;
                }
                if (empty(good)) break;
            }
            if (empty(good)) continue;
            for (int j = 0; j < std::min(limit, 512); ++j) {
                if (!(good[j / 64] >> (j % 64) & 1)) continue;
                if (result.two > UINT64_MAX - entry.count) std::abort();
                result.two += entry.count;
            }
        }
    }
}

void first(const Experiment &g, const W data[2], W e, Counts &result) {
    V row[40]; // 3*width + 2*t1
    for (int offset = 0; offset < (1 << t1); offset += 512) {
        Table tab;
        tab.known(0, data[0]);
        tab.known(1, data[1]);
        tab.known(2, e);
        V live = ~V{};
        for (int a = 0; a < 2; ++a) {
            cone(row, t1, 3 * width, offset, 0, 0, data[a] | (e << width), 2 * width, g.first.example);
            for (int j = 0; j < 3; ++j) live = tab.add(live, label(words[a][j]), row + j * width);
            if (empty(live)) break;
        }
        for (int lane = 0; lane < 8; ++lane) {
            W bits = live[lane];
            while (bits) {
                int k = __builtin_ctzll(bits);
                bits &= bits - 1;
                int left = offset + 64 * lane + k;
                if (left >= (1 << t1)) continue;
                result.one += g.first.count;
                ++result.partial;
                result.combined += g.tails.size();
                second(g, data, e, tab, lane, k, left, result);
            }
        }
    }
}

Counts solve(const Experiment &g) {
    Counts r;
    W bound = W{1} << width;
    for (W z = 0; z < bound; ++z) {
        for (W o = 0; o < bound; ++o) {
            if (z == o) continue;
            W data[2] = {z, o};
            for (W e = 0; e < bound; ++e)
                if (e != z && e != o) first(g, data, e, r);
        }
    }
    return r;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    width = std::stoi(argv[1]);
    int tau = std::stoi(argv[2]);
    exact = string(argv[3]) == "exact";
    if (width < 2 || width > 4 || tau < 2 * width || tau > 2 * width + 2 ||
        (!exact && string(argv[3]) != "lookup"))
        return 2;
    t1 = tau + width;
    t2 = 2 * tau + width;
    short_tail = t1 + width;
    long_tail = t2 + 2 * width;
    setup();
    auto s = classes(short_tail), r = classes(long_tail);
    map<W, int> id;
    vector<Experiment> g;
    for (auto kv : s) {
        id[kv.first] = g.size();
        g.push_back({kv.second, {}});
    }
    for (auto kv : r) g[id.at(signature(kv.second.example, short_tail))].tails.push_back(kv.second);

    Counts sum;
#pragma omp parallel for schedule(dynamic)
    for (size_t j = 0; j < g.size(); j++) {
        Counts v = solve(g[j]);
#pragma omp critical
        {
            sum.one += v.one;
            if (sum.two > UINT64_MAX - v.two) std::abort();
            sum.two += v.two;
            sum.partial += v.partial;
            sum.combined += v.combined;
        }
    }
    cout << "{\"classes\":[" << s.size() << ',' << r.size() << "],\"one_bit_matches\":" << sum.one
         << ",\"matches\":" << sum.two << ",\"one_bit_classes\":" << sum.partial
         << ",\"extensions\":" << sum.combined << "}\n";
}
