// Reproduce the two finite rank certificates. The Lean proofs of the
// inequalities are independent of the search and of all pruning choices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
using W = __uint128_t;
struct Hash {
    size_t operator()(W x) const {
        return size_t(x) ^ (size_t(x >> 64) * 0xd1b54a32d192ed03ULL);
    }
};

W pass(W x) {
    for (int i = 0; i < 4; ++i) x = (2*x + (i != 0)) ^ (x | (x >> 1));
    return x;
}

// Visit each distinct successor at the same precision. An odd budget
// input first acquires a block. An odd pace input is terminal.
template<class F>
void successors(W x, int w, bool pace, F f) {
    W mask = (W(1) << w) - 1;
    if (x & 1) {
        if (!pace) f(pass(50 + 128*x) & mask);
        return;
    }
    W out[16];
    int count = 0;
    for (W b = 0; b < 16; ++b) {
        W y = pass(x | (b << w)) & mask;
        if (find(out, out + count, y) != out + count) continue;
        out[count++] = y;
        f(y);
    }
}

struct Arc { int from, next; };
struct Node {
    int child = -1, head = -1;
    uint16_t rank = 0;
    bool fee = false, joined = false, possible = false;
};
struct Tree {
    vector<Node> nodes;
    vector<Arc> edges;

    int seek(W x, int w) const {
        int j = x & 255;
        for (int k = 8; k < w && nodes[j].child >= 0; ++k)
            j = nodes[j].child + int(x >> k & 1);
        return j;
    }

    void link(int u, int v) {
        edges.push_back({u, nodes[v].head});
        nodes[v].head = int(edges.size()) - 1;
    }

    template<class F>
    void incoming(int j, F f) const {
        for (int k = nodes[j].head; k >= 0; k = edges[k].next)
            f(edges[k].from);
    }

    // The current frontier occupies consecutive nodes in the prefix tree.
    // Budget refinement selects components containing an odd vertex.
    // Pace refinement selects cycles from which a stop may be reachable.
    vector<char> refine(const vector<W> &x, int w, int start, bool pace) {
        const int n = int(x.size());
        unordered_map<W, int, Hash> index;
        index.reserve(n);
        for (int i = 0; i < n; ++i) index.emplace(x[i], i);
        Tree graph;
        graph.nodes.resize(n);
        vector<int> live;
        auto enable = [&](int i) {
            if (nodes[start + i].possible) return;
            nodes[start + i].possible = true;
            live.push_back(i);
        };
        for (int i = 0; i < n; ++i) {
            if (!pace || (x[i] & 1)) enable(i);
            successors(x[i], w, pace, [&](W y) {
                auto found = index.find(y);
                if (found != index.end()) graph.link(i, found->second);
                else if (pace && nodes[seek(y, w)].possible) enable(i);
            });
        }
        for (size_t k = 0; k < live.size(); ++k) graph.incoming(live[k], enable);

        // Tarjan on the reversed edges. Component membership is independent
        // of orientation. Only unresolved cycles need another input bit.
        vector<int> order(n), low(n), stack;
        vector<char> done(n), split(n);
        int counter = 0;
        auto visit = [&](auto &&self, int i) -> void {
            order[i] = low[i] = ++counter;
            stack.push_back(i);
            bool loop = false;
            for (int a = graph.nodes[i].head; a >= 0; a = graph.edges[a].next) {
                int j = graph.edges[a].from;
                if (!nodes[start + j].possible) continue;
                loop |= i == j;
                if (!order[j]) {
                    self(self, j);
                    low[i] = min(low[i], low[j]);
                } else if (!done[j]) low[i] = min(low[i], order[j]);
            }
            if (low[i] != order[i]) return;
            bool cyclic = loop || stack.back() != i, mark = pace;
            int k = int(stack.size());
            do { --k; mark |= bool(x[stack[k]] & 1); } while (stack[k] != i);
            while (int(stack.size()) > k) {
                int a = stack.back();
                done[a] = true;
                split[a] = mark && cyclic;
                stack.pop_back();
            }
        };
        for (int i : live) if (!order[i]) visit(visit, i);
        return split;
    }

    void build(bool pace) {
        const int last = pace ? 43 : 71;
        nodes.reserve(pace ? 65000 : 19000000);
        edges.reserve(pace ? 200000 : 39000000);
        nodes.resize(256);
        vector<W> x(256);
        iota(x.begin(), x.end(), W(0));
        int start = 0;
        for (int w = 8; w <= last; ++w) {
            auto split = refine(x, w, start, pace);
            int n = int(x.size()), base = int(nodes.size());
            vector<W> next;
            for (int k = 0; k < n; ++k) {
                // Preserve the order used in the greedy compression.
                int i = pace || w == 8 ? k : 2*(k % (n/2)) + k/(n/2);
                if (!split[i]) continue;
                if (w == last) {
                    if (!pace || x[i] % 128 != 50)
                        throw runtime_error("unresolved positive cycle");
                    continue;
                }
                int u = start+i, child = int(nodes.size());
                nodes[u].child = child;
                nodes.resize(child+2);
                link(u, child);
                link(u, child+1);
                next.push_back(x[i]);
                next.push_back(x[i] + (W(1) << w));
            }
            for (int i = 0; i < n; ++i) {
                int u = start+i;
                auto &r = nodes[u];
                if (r.child >= 0) continue;
                r.fee = pace ? x[i] % 128 != 50 : bool(x[i] & 1);
                if (x[i] & 1) r.rank = 1;
                int out[16], used = 0;
                successors(x[i], w, pace, [&](W y) {
                    int v = seek(y, w);
                    if (find(out, out+used, v) != out+used) return;
                    out[used++] = v;
                    link(u,v);
                });
            }
            x.swap(next);
            start = base;
        }
        cerr << nodes.size() << " nodes, " << edges.size() << " arcs\n";
    }

    void solve(int bound) {
        deque<int> todo;
        for (int i = 0; i < int(nodes.size()); ++i)
            if (nodes[i].rank) todo.push_back(i);
        while (!todo.empty()) {
            int v = todo.front();
            todo.pop_front();
            nodes[v].joined = false;
            incoming(v, [&](int u) {
                auto &r = nodes[u];
                int a = nodes[v].rank + r.fee;
                if (a <= r.rank) return;
                if (a > bound) throw runtime_error("rank overflow");
                r.rank = a;
                if (!r.joined) todo.push_back(u);
                r.joined = true;
            });
        }
        for (auto &r : nodes) r.joined = r.child < 0;
    }

    // Impose equality on two terminal children when the resulting
    // constraints can be met. In the large table this may raise other
    // ranks, including ranks assigned by an earlier merge.
    void compress(bool pace, int bound) {
        const int n = int(nodes.size());
        vector<int> parent(n, -1), head(n+1), to(edges.size());
        for (auto a : edges) ++head[a.from];
        partial_sum(head.begin(), head.end(), head.begin());
        for (int i = 0; i < n; ++i) {
            incoming(i, [&](int j) { to[--head[j]] = i; });
            int c = nodes[i].child;
            if (c >= 0) parent[c] = parent[c+1] = i;
        }
        // The upper bounds propagate in the opposite direction.
        vector<unsigned char> upper(n, bound);
        vector<char> queued(n);
        deque<int> todo;
        auto lower = [&](int i, int u) {
            if (u >= upper[i]) return;
            if (u < nodes[i].rank) throw runtime_error("inconsistent upper bound");
            upper[i] = u;
            if (!queued[i]) todo.push_back(i);
            queued[i] = true;
        };
        auto propagate = [&]() {
            while (!todo.empty()) {
                int i = todo.front();
                todo.pop_front();
                queued[i] = false;
                if (parent[i] >= 0 && nodes[parent[i]].joined)
                    lower(parent[i], upper[i]);
                for (int j = head[i]; j < head[i+1]; ++j)
                    lower(to[j], upper[i] - nodes[i].fee);
            }
        };
        if (!pace) {
            for (int i = 0; i < n; ++i)
                if (nodes[i].fee) { todo.push_back(i); queued[i] = true; }
            propagate();
        }

        vector<pair<int,int>> log;
        for (int i = n-1; i >= 0; --i) {
            auto &v = nodes[i];
            int a = v.child, b = a+1;
            if (a < 0 || !nodes[a].joined || !nodes[b].joined) continue;
            if (pace) {
                v.joined = nodes[a].rank == nodes[b].rank;
                continue;
            }
            int high = min(upper[a], upper[b]);
            if (v.rank > high) continue;
            v.joined = true;
            log.clear();
            bool fail = false;
            auto raise = [&](int j, int val) {
                if (val <= nodes[j].rank) return;
                if (j == i || val > upper[j]) { fail = true; return; }
                log.emplace_back(j, nodes[j].rank);
                nodes[j].rank = val;
            };
            raise(a, v.rank);
            raise(b, v.rank);
            for (size_t k = 0; k < log.size(); ++k) {
                // This work limit only affects compression.
                if (fail || k >= 45000) { fail = true; break; }
                int h = log[k].first;
                auto &r = nodes[h];
                if (r.joined && r.child >= 0) {
                    raise(r.child, r.rank);
                    raise(r.child+1, r.rank);
                }
                incoming(h, [&](int j) { raise(j, r.rank + nodes[j].fee); });
            }
            if (fail) {
                v.joined = false;
                for (auto it = log.rbegin(); it != log.rend(); ++it)
                    nodes[it->first].rank = it->second;
            } else {
                lower(i, high);
                propagate();
            }
        }
        for (int i = 0; i < n; ++i) {
            incoming(i, [&](int j) {
                if ((!pace || nodes[i].rank) && nodes[j].rank < nodes[i].rank + nodes[j].fee)
                    throw runtime_error("incorrect certificate");
            });
        }
    }

    // Write 256 subtrees in increasing order of the low byte. A leaf
    // is one rank byte. A fork is 128 + maximum, then its two children.
    void write(ostream &out, int i) const {
        auto &r = nodes[i];
        out.put(char(r.rank + (r.joined ? 0 : 128)));
        if (!r.joined) {
            write(out, r.child);
            write(out, r.child+1);
        }
    }
};

void generate(bool pace, const string &file) {
    Tree t;
    int maxRank = pace ? 122 : 87;
    t.build(pace);
    t.solve(maxRank);
    t.compress(pace, maxRank);
    ofstream out(file, ios::binary);
    out.exceptions(ios::badbit | ios::failbit);
    for (int i = 0; i < 256; ++i) t.write(out, i);
    out.close();
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "Usage: watch_ranks PACE.tree BUDGET.tree\n";
        return 2;
    }
    try {
        generate(true, argv[1]);
        generate(false, argv[2]);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
