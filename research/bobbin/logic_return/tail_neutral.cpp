// Test the pending population on prefixes of both passive histories.
// Graph.passiveGuard proves necessity for the single high 2.
// A different tentative pending unit can be given as the third argument.

#include "tail_lane.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using lane::Path;
using lane::Stack;
using std::string;

bool neutral(const string &unit, int first, const string &phases) {
    string u = unit, v;
    for (int i = -1; i < int(phases.size()); ++i) {
        // Net cursor shift is the number of threes modulo five.
        if (std::count(u.begin(), u.end(), '3') % 5) return false;
        lane::sweep(v, u, i < 0 ? first : phases[i] - '0');
        u.swap(v);
    }
    return true;
}

// A digit of the controller image acts on the first eight stored
// cursors independently of the rest. Precompute all 5^8 transitions.
// For a shorter test, store only the requested number of cursors.
struct Table {
    struct Node {
        int next[5]{};
        int mask[2]{};
    };

    int width;
    std::vector<Node> nodes;

    int index(const string &a) const {
        int k = 0;
        for (int i = 0; i < width; ++i) k = 5 * k + a[i] - '0';
        return k;
    }

    Table(const std::array<Path, 2> &paths, const string &unit, int depth)
        : width(depth ? std::min(8, depth - 1) : 8) {
        int n = 1;
        for (int i = 0; i < width; ++i) n *= 5;
        nodes.resize(n);
        Stack stack(paths[0]);
        for (int k = 0; k < n; ++k) {
            int q = k;
            string w(width, '0');
            for (int i = width - 1; i >= 0; --i) {
                w[i] += char(q % 5);
                q /= 5;
            }
            auto &a = nodes[k];
            for (int i = 0; i < 5; ++i) {
                stack.cursors = w;
                stack.data.clear();
                stack.extend(0, i);
                a.next[i] = index(stack.cursors);
                if (neutral(unit, i, w))
                    for (int b : {0, 1}) a.mask[b] |= 1 << ((i + 5 - paths[b].first) % 5);
            }
        }
    }
};

struct Search {
    std::array<Path, 2> paths;
    string unit, word;
    int bound;
    bool list;
    Table tab;
    std::uint64_t visited = 0, early = 0, passed = 0;

    Search(std::array<Path, 2> paths_, string unit_, int mass, int depth, bool list_)
        : paths(std::move(paths_)), unit(std::move(unit_)), bound(mass), list(list_),
          tab(paths, unit, depth) {
        if (depth)
            for (auto &p : paths) p.before.resize(depth - 1);
    }

    void check(int roots) {
        ++early;
        for (int b : {0, 1}) {
            Stack stack(paths[b]);
            for (char d : word) stack.extend(0, (d - '0' + paths[b].first) % 5);
            for (int r = 0; r < 5; ++r)
                if ((roots & (1 << r)) &&
                    !neutral(unit, (r + paths[b].first) % 5, stack.cursors))
                    roots ^= 1 << r;
            if (!roots) return;
        }
        ++passed;
        if (list) std::cout << (word.empty() ? "-" : word) << ' ' << roots << '\n';
    }

    void dfs(int a, int b) {
        ++visited;
        auto &x = tab.nodes[a];
        auto &y = tab.nodes[b];
        int roots = x.mask[0] & y.mask[1];
        if (roots) check(roots);
        if (int(word.size()) == bound) return;
        for (int d = 0; d < 5; ++d) {
            word += char('0' + d);
            dfs(x.next[(d + paths[0].first) % 5], y.next[(d + paths[1].first) % 5]);
            word.pop_back();
        }
    }

    void run() {
        dfs(tab.index(paths[0].before), tab.index(paths[1].before));
        std::cout << "visited " << visited << "\nearly " << early << "\npassed " << passed << '\n';
    }
};
} // namespace

int main(int argc, char **argv) {
    bool list = argc > 1 && string(argv[argc - 1]) == "--list";
    if (list) --argc;
    if (argc < 3 || argc > 5) {
        std::cerr << "usage: tail_neutral base25|230022 mass [unit [depth]] [--list]\n";
        return 2;
    }
    try {
        auto paths = lane::paths(argv[1]);
        int mass = std::stoi(argv[2]);
        string unit = argc >= 4 ? argv[3] : "2";
        int depth = argc == 5 ? std::stoi(argv[4]) : 0;
        if (mass < 0 || mass > 16 || depth < 0 ||
            depth > 1 + int(std::min(paths[0].before.size(), paths[1].before.size())))
            throw std::invalid_argument("use mass 0..16 and a depth through the first wait");
        if (unit.empty() || unit.find_first_not_of("01234") != string::npos)
            throw std::invalid_argument("supply a nonempty unit of digits 0..4");
        Search(paths, unit, mass, depth, list).run();
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
