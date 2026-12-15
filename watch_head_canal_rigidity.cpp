// Discover an eastward extension for a pair of Canal rays.
// The independent checker can reproduce the implications without
// replaying the 54,773,486-node prefix search.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int T = 533;
bool B[T];
using U = __uint128_t;
using W = unsigned long long;
// A binary trie for every phase, in low-bit first order. A positive
// entry gives the index of the zero child. The next index is its sibling.
// Negative entries record a failed local guard, successor or predecessor.
static vector<int> links;
struct Raw {
    int k, i, w, d, u, v;
    int child[4];
    W bits[2];
};
unordered_map<int, int> seen;
vector<Raw> proof;
int visit(int k, int i, int w, U x);
// Stop at the shortest rejected prefix of this child.
int earlier(int i, int w, U x) {
    int k = i * 2 + (x & 1);
    int d = 1;
    while (d < w && links[k] > 0) {
        k = links[k] + int((x >> d) & 1);
        d++;
    }
    assert(links[k] < 0);
    return visit(k, i, d, x % ((U)1 << d));
}
int visit(int k, int i, int w, U x) {
    auto [it, ins] = seen.emplace(k, -1);
    if (!ins) {
        assert(it->second >= 0);
        return it->second;
    }
    assert(k >= 0 && k < (int)links.size() && links[k]);
    Raw r = {k, i, w, links[k], 0, 1, {-1, -1, -1, -1}, {W(x), W(x >> 64)}};
    auto add = [&](int j, int t, int shift) {
        auto &c = proof[t];
        r.child[j] = t;
        r.u = max(r.u, c.u - shift);
        r.v = max(r.v, c.v + shift);
    };
    U H = (U)1 << w;
    if (links[k] > 0) {
        r.d = 1;
        for (int j = 0; j < 2; j++)
            add(j, visit(links[k] + j, i, w + 1, x + j * H), 0);
    } else if (links[k] == -2) {
        r.d = 2;
        for (int j = 0; j < 4; j++) {
            U z = x + j * H;
            add(j, earlier((i + T - 40) % T, w, (z ^ (z >> 1 | z >> 2)) % H), 1);
        }
    } else if (links[k] == -3) {
        r.d = 3;
        for (int j = 0; j < 4; j++) {
            U y = j;
            for (int b = w - 1; b >= 0; b--)
                y = (y << 1) | ((x >> b & 1) ^ bool(y & 3));
            add(j, earlier((i + 40) % T, w, y), -1);
        }
    } else {
        assert(links[k] == -1);
        r.d = 0;
    }
    int p = proof.size();
    proof.push_back(r);
    return seen[k] = p;
}
void certify(const char *path) {
    int u = 0, v = 0, r = 0, m = 0;
    for (int i = 0; i < T; i++) {
        auto &x = proof[visit(i * 2 + !B[i], i, 1, !B[i])];
        u = max(u, x.u);
        v = max(v, x.v);
        if (x.u + x.v > m) {
            r = i;
            m = x.u + x.v;
        }
        if (x.u + x.v > 30)
            printf("phase %d u%d v%d proof %zu\n", i, x.u, x.v, proof.size());
    }
    printf("trie=%zu proof=%zu u=%d v=%d hardest phase=%d len=%d\n", links.size(), proof.size(),
           u, v, r, m);
    if (!path)
        return;
    FILE *f = fopen(path, "wb");
    if (!f)
        throw runtime_error("could not write certificate");
    // Little-endian layout <10iQQ on the native search machines.
    static_assert(sizeof(Raw) == 56);
    if (fwrite(proof.data(), sizeof(Raw), proof.size(), f) != proof.size() || fclose(f))
        throw runtime_error("incomplete certificate");
}

// Directed edges point to the next phase. There are at most four
// successors (two free bits), and at most four predecessors (two free
// bits and left permutivity). The low nibble retains *all* witnesses.
struct Vertex {
    int id;
    int i;
    int n;
    int f[4], b[4];
    int nf, nb;
    bool error;
    void add(int d, int m, int j) {
        int *adj = (d ? f : b);
        int &count = (d ? nf : nb);
        for (int k = 0; k < count; k++)
            if ((adj[k] >> 4) == j) {
                adj[k] |= m;
                return;
            }
        assert(count < 4);
        adj[count++] = (j << 4) | m;
    }
    void rm(bool d, int j) {
        int *adj = (d ? f : b);
        int &count = (d ? nf : nb);
        for (int k = 0; k < count; k++)
            if ((adj[k] >> 4) == j) {
                adj[k] = adj[--count];
                return;
            }
        assert(false);
    }
};
struct Graph {
    vector<Vertex> v;
    void connect(int i, int j, int m) {
        if (!m)
            return;
        v[i].add(1, m, j);
        v[j].add(0, m, i);
    }
    // Prune vertices lacking either type of support, cascading to
    // incident neighbors. Compact only after every index is remapped.
    void trim() {
        vector<int> q;
        const int N = v.size();
        for (int i = 0; i < N; i++) {
            auto &x = v[i];
            if (!x.nf || !x.nb) {
                if (links[x.id] != -1)
                    links[x.id] = !x.nf ? -2 : -3;
                q.push_back(i);
                x.n = -1;
            }
        }
        for (unsigned k = 0; k < q.size(); k++) {
            int i = q[k];
            auto &x = v[i];
            for (bool d : {false, true}) {
                int *adj = (d ? x.f : x.b);
                int count = (d ? x.nf : x.nb);
                for (int k = 0; k < count; k++) {
                    int j = adj[k] >> 4;
                    auto &y = v[j];
                    if (y.n < 0)
                        continue;
                    y.rm(!d, i);
                    if (!y.nf || !y.nb) {
                        links[y.id] = !y.nf ? -2 : -3;
                        q.push_back(j);
                        y.n = -1;
                    }
                }
            }
        }
        int r = 0;
        for (auto &x : v)
            if (x.n >= 0)
                x.n = r++;
        for (auto &x : v)
            if (x.n >= 0) {
                for (int j = 0; j < x.nf; j++)
                    x.f[j] = (v[x.f[j] >> 4].n << 4) | (x.f[j] & 15);
                for (int j = 0; j < x.nb; j++)
                    x.b[j] = (v[x.b[j] >> 4].n << 4) | (x.b[j] & 15);
            }
        for (auto &x : v)
            if (x.n >= 0)
                v[x.n] = x;
        v.resize(r);
    }
    void init() {
        v.resize(4 * T);
        links.resize(6 * T);
        links.reserve(60000000);
        for (int k = 0; k < 2 * T; k++)
            links[k] = 2 * T + 2 * k;
        for (int i = 0; i < T; i++) {
            int j = (i + T - 40) % T;
            for (int x = 0; x < 4; x++) {
                v[4 * i + x].i = i;
                v[4 * i + x].id = 2 * T + 4 * i + 2 * (x & 1) + (x >> 1);
                v[4 * i + x].error = bool(x & 1) != B[i];
                if ((B[(i + T - 1) % T] || bool(x & 1) == B[i]) &&
                    bool(x) == (B[i] || B[(i + 1) % T])) {
                    for (int a = 0; a < 4; a++) {
                        int w = x + 4 * a;
                        connect(4 * i + x, 4 * j + ((w ^ (w >> 1 | w >> 2)) & 3), 1 << a);
                    }
                } else
                    links[v[4 * i + x].id] = -1;
            }
        }
        trim();
    }
    // Extend every surviving prefix by one bit a. For an old edge
    // witnessed by a,b, the next bit is a XOR (b OR c), with c free.
    // The new edge keeps b,c as its two-bit witness.
    void extend() {
        Graph g;
        g.v.resize(2 * v.size());
        for (int i = 0; i < (int)v.size(); i++) {
            auto &x = v[i];
            links[x.id] = links.size();
            for (int a = 0; a < 2; a++) {
                g.v[2 * i + a].id = links.size();
                links.push_back(0);
                g.v[2 * i + a].i = x.i;
                g.v[2 * i + a].error = x.error;
            }
            for (int z = 0; z < x.nf; z++) {
                int y = x.f[z], j = y >> 4;
                for (int a = 0; a < 2; a++)
                    for (int b = 0; b < 2; b++)
                        if (y & (1 << (a + 2 * b))) {
                            for (int c = 0; c < 2; c++)
                                g.connect(2 * i + a, 2 * j + (a ^ (b | c)), 1 << (b + 2 * c));
                        }
            }
        }
        v.swap(g.v);
    }
    int count(int w) {
        int a[T] = {}, q = 0, r = 0;
        for (auto &x : v)
            if (x.error) {
                a[x.i]++;
                q++;
            }
        for (int z : a)
            r += z > 0;
        printf("w=%d %zu total %d errors %d phases ", w, v.size(), q, r);
        if (r < 20)
            for (int i = 0; i < T; i++)
                if (a[i])
                    printf(" %d(%d)", i, a[i]);
        puts("");
        fflush(stdout);
        return q;
    }
};
int main(int argc, char **argv) try {
    if (argc > 2)
        throw invalid_argument("usage: canal_rigidity [output.bin]");
    int a = 0x13d6, b = 0x1290;
    for (int i = 0; i < T; i++) {
        B[(T - i) % T] = a & 1;
        auto c = ((a >> 1) | ((a & 1) << 12)) ^ (a | b);
        b = a;
        a = c;
    }
    Graph g;
    g.init();
    for (int w = 2; w <= 69; w++) {
        if (!g.count(w)) {
            certify(argc == 2 ? argv[1] : nullptr);
            return 0;
        }
        if (g.v.size() > 2000000 || w == 69)
            break;
        g.extend();
        g.trim();
    }
    throw runtime_error("unexpected unresolved phase");
} catch (const exception &e) {
    fprintf(stderr, "%s\n", e.what());
    return 1;
}
