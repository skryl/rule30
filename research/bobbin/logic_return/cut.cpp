// Autonomous register p, U^N U[:t]. A nonzero shift of U exposes a
// low digit of N. See BobbinLogicReturnCut.lean for the sweep formula.
// This is a finite native check, separate from the Lean proof.
#include "tail_pulse.hpp"
#include <iostream>
#include <map>
#include <set>
#include <tuple>

namespace {
using pulse::image;
using pulse::shift;
using pulse::translate;
using std::string;
using std::vector;

struct Cut {
    string unit;
    int cursor, split;
    auto key() const { return std::tie(unit, cursor, split); }
    bool operator==(const Cut &b) const { return key() == b.key(); }
    bool operator<(const Cut &b) const { return key() < b.key(); }
};

class Check {
    static constexpr int mass_limit = 5;
    std::map<Cut, int> index;
    vector<Cut> states, path;
    vector<std::set<int>> edges;
    vector<int> ranks;
    int depth = 0, width = 0;
    long long roots = 0, visits = 0, safe = 0, outside = 0, loops = 0, reaches = 0;

    int enter(const Cut &b) {
        auto [it, fresh] = index.emplace(b, int(states.size()));
        if (fresh) {
            states.push_back(b);
            edges.emplace_back();
        }
        return it->second;
    }

    // Visit all exact decompositions of the output as powers. A root
    // of length r absorbs each complete r-letter chunk of the fringe.
    // Forget the resulting count and allow all five next digits.
    void walk(int origin, const Cut &v) {
        if (v.unit.empty()) return;
        // Failing either resource check aborts the entire run.
        if (path.size() > 500 || v.unit.size() > 4096)
            throw std::runtime_error("unresolved neutral traversal");
        width = std::max(width, int(v.unit.size()));
        depth = std::max(depth, int(path.size()));
        int n = int(v.unit.size());
        for (int r = 1; r <= n; ++r) {
            if (n % r || !std::equal(v.unit.begin()+r, v.unit.end(), v.unit.begin()))
                continue;
            Cut b{v.unit.substr(0,r), v.cursor, v.split % r};
            ++visits;
            if (shift(b.unit)) {
                int m = int(image(b.unit).size());
                if (m == 0 || m > mass_limit) {
                    ++outside;
                    continue;
                }
                int j = enter(b);
                if (origin >= 0) edges[origin].insert(j);
                ++reaches;
                continue;
            }
            // At 4, the alphabet without 3 is closed. At 0 the
            // alphabet 012 is closed. Every prefix has zero shift too.
            if ((b.cursor == 4 && b.unit.find('3') == string::npos) ||
                (b.cursor == 0 && b.unit.find_first_of("34") == string::npos)) {
                ++safe;
                continue;
            }
            if (std::find(path.begin(), path.end(), b) != path.end()) {
                ++loops;
                continue;
            }
            path.push_back(b);
            string pre = b.unit.substr(0, b.split);
            walk(origin, {translate(image(b.unit), b.cursor),
                          (b.cursor+shift(pre)) % 5, int(image(pre).size())});
            path.pop_back();
        }
    }

    // For every possible first emitted word and nonzero shift, the
    // five-copy bulk is a staircase. Allow all cursors and all cuts
    // even if some cannot come from any actual input.
    void seed(string &w, int n) {
        if (n) {
            for (int i = 0; i < 5; ++i) {
                w += char('0'+i);
                seed(w, n-1);
                w.pop_back();
            }
            return;
        }
        for (int d = 1; d < 5; ++d) {
            string v = w;
            for (int i = 1; i < 5; ++i) v += translate(w, i*d);
            for (int p = 0; p < 5; ++p) {
                for (int t = 0; t < int(v.size()); ++t) {
                    ++roots;
                    walk(-1, {v, p, t});
                }
            }
        }
    }

    // From a known pressure state all later choices are determined
    // by a, the residue of the current count, and any power recuts.
    void successors(int i) {
        auto b = states.at(i);
        string pre = b.unit.substr(0, b.split);
        string w = translate(image(b.unit), b.cursor), v = w;
        int d = shift(b.unit);
        for (int j = 1; j < 5; ++j) v += translate(w, j*d);
        for (int a = 0; a < 5; ++a)
            walk(i, {v, (b.cursor+a*d+shift(pre)) % 5,
                     int(a*w.size()+image(pre).size())});
    }

    int rank(int i) {
        if (ranks.at(i) == -1) throw std::runtime_error("pressure cycle");
        if (ranks[i]) return ranks[i];
        ranks[i] = -1;
        int z = 1;
        for (int j : edges[i]) z = std::max(z, rank(j)+1);
        return ranks[i] = z;
    }

public:
    void run() {
        string w;
        for (int i = 1; i <= mass_limit; ++i) seed(w, i);
        ranks.resize(states.size());
        for (int i = 0; i < int(ranks.size()); ++i) successors(i);
        if (ranks.size() != states.size())
            throw std::runtime_error("first-event cover missed a successor");
        int top = 0;
        std::size_t links = 0;
        for (int i = 0; i < int(states.size()); ++i) {
            top = std::max(top, rank(i));
            links += edges[i].size();
            const auto &b = states[i];
            if (b.unit.size() != 5)
                std::cout << "exception " << b.cursor << ' ' << b.unit << ' ' << b.split << '\n';
        }
        std::cout << "roots " << roots << " next " << states.size()
                  << " links " << links << " pressure_bound " << (top+1) << '\n'
                  << "visits " << visits << " safe " << safe << " outside " << outside
                  << " loops " << loops << " reaches " << reaches << '\n'
                  << "neutral_depth " << depth << " width " << width << '\n';
    }
};
} // namespace

int main() {
    Check().run();
}
