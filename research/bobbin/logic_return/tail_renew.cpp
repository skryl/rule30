// A necessary test for wrapped, possibly changing controller sections.
// See BobbinLogicTailRenew.lean and BobbinLogicTailRenewState.lean.
// No search here fixes the controller's right clock or its two flanks.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using Key = std::uint32_t;

struct Path {
    int first;
    string before, after;

    explicit Path(const string &s) {
        auto k = s.find('_');
        if (k == string::npos || k == 0 || s.find('_', k + 1) != string::npos ||
            s.find_first_not_of("01234_") != string::npos)
            throw std::invalid_argument("use digits 0 through 4 with one internal underscore");
        first = s[0] - '0';
        before = s.substr(1, k - 1);
        // One final sweep compares the ordinary normalized high words.
        after = s.substr(k + 1) + "0";
    }
};

// The two arms may wait different numbers of 00 pairs at the underscore.
std::array<Path, 2> paths(const string &name) {
    if (name == "base25")
        return {Path("02401441402211124444110311200204441113141044_1"),
                Path("33441202002200104124432321200204441113141044_1")};
    if (name == "230022")
        return {Path("42430241121144444444444441134441044411_040"),
                Path("034110300414143144444104444411_1444100")};
    throw std::invalid_argument("unknown family");
}

char high(int p, int c) {
    return char('0' + (p + (c == 0 ? 0 : c == 2 ? 1 : 2)) % 5);
}

// Stream one additional normalized symbol down all pre-wait sweeps.
// The array of cursors records the state at the end of the current prefix.
struct Stack {
    string cursors, data;
    explicit Stack(const Path &p) : cursors(p.before) {}

    void extend(std::size_t i, int c) {
        if (i == cursors.size()) {
            data += char('0' + c);
            return;
        }
        auto &p = cursors[i];
        if (c == 3) {
            p = p == '4' ? '0' : char(p + 1);
            return;
        }
        extend(i + 1, high(p - '0', c) - '0');
        if (c == 4) extend(i + 1, (p - '0' + 3) % 5);
    }
};

void sweep(string &dest, const string &src, int p) {
    dest.clear();
    for (char c : src) {
        if (c == '3') p = (p + 1) % 5;
        else {
            dest += high(p, c - '0');
            if (c == '4') dest += char('0' + (p + 3) % 5);
        }
    }
}

Key encode(const string &s) {
    Key n = 1;
    for (char c : s) n = 5 * n + c - '0';
    return n;
}

string decode(Key n) {
    string s;
    for (; n > 1; n /= 5) s += char('0' + n % 5);
    std::reverse(s.begin(), s.end());
    return s;
}

// Two words have the same code exactly up to a constant residue shift.
Key relative(const string &s) {
    Key n = 1;
    for (std::size_t i = 1; i < s.size(); ++i) n = 5 * n + (s[i] + 5 - s[0]) % 5;
    return n;
}

enum class Mode { copy, closed, escape };

struct Search {
    std::array<Path, 2> lane;
    std::size_t bound;
    int waits;
    Mode mode;
    std::vector<Key> candidates;
    std::vector<bool> live;
    std::uint64_t visited = 0;

    Search(const string &family, int mass, int q, const string &test)
        : lane(paths(family)), bound(mass), waits(q) {
        if (mass < 1 || mass > 12 || q < 1 || q > 1024)
            throw std::invalid_argument("mass 1..12 and wait count 1..1024 required");
        if (test == "copy") mode = Mode::copy;
        else if (test == "closed") mode = Mode::closed;
        else if (test == "escape") mode = Mode::escape;
        else throw std::invalid_argument("unknown search mode");
        Key size = 2;
        for (int i = 1; i < mass; ++i) size *= 5;
        live.resize(size);
    }

    bool match(const string &z, const string &w, bool prune) const {
        if (z.empty()) return false;
        if (mode == Mode::escape && z.size() > bound) return true;
        if (mode != Mode::copy && !prune) return true;
        // At every cut allow every possible displacement of the successor.
        const std::size_t low = mode == Mode::copy ? w.size() : 1;
        const std::size_t high = mode == Mode::copy ? w.size() : bound;
        for (std::size_t k = 0; k + low <= z.size(); ++k) {
            Key n = 1;
            for (std::size_t m = 1; m <= high && k + m <= z.size(); ++m) {
                if (m > 1) n = 5 * n + (z[k + m - 1] + 5 - z[k]) % 5;
                if (m >= low && (mode == Mode::copy ? n == relative(w) : live[n]))
                    return true;
            }
        }
        return false;
    }

    bool accepts(int b, string u, const string &w, bool prune) const {
        if (u.empty()) return false;
        string v, z, checkpoint = u;
        for (int k = 0; k < waits; ++k) {
            z = u;
            for (char c : lane[b].after) {
                sweep(v, z, c - '0');
                z.swap(v);
            }
            if (match(z, w, prune)) return true;
            sweep(v, u, 0);
            sweep(u, v, 0);
            // Equality with a previously tested complete word is sufficient.
            if (u == checkpoint) return false;
            if ((k & (k + 1)) == 0) checkpoint = u;
        }
        // An unclosed wait orbit is never an exclusion in escape mode.
        return mode == Mode::escape;
    }

    void enumerate(Stack &a, Stack &b, string &w) {
        if (!w.empty()) {
            ++visited;
            if (accepts(1, b.data, w, false) && accepts(0, a.data, w, false))
                candidates.push_back(encode(w));
        }
        if (w.size() == bound) return;
        const string p = a.cursors, q = b.cursors;
        const auto m = a.data.size(), n = b.data.size();
        for (int i = 0; i < 5; ++i) {
            a.extend(0, (lane[0].first + i) % 5);
            b.extend(0, (lane[1].first + i) % 5);
            w += char('0' + i);
            enumerate(a, b, w);
            w.pop_back();
            a.cursors = p;
            b.cursors = q;
            a.data.resize(m);
            b.data.resize(n);
        }
    }

    bool survives(int b, const string &w) const {
        Stack st(lane[b]);
        for (char c : w) st.extend(0, (lane[b].first + c - '0') % 5);
        return accepts(b, st.data, w, true);
    }

    void run(bool list) {
        Stack a(lane[0]), b(lane[1]);
        string w;
        enumerate(a, b, w);
        std::cout << "visited " << visited << "\nremaining " << candidates.size();
        while (mode != Mode::copy && !candidates.empty()) {
            std::fill(live.begin(), live.end(), false);
            for (Key id : candidates) live[relative(decode(id))] = true;
            auto old = candidates.size();
            auto removed = std::remove_if(candidates.begin(), candidates.end(), [&](Key id) {
                string u = decode(id);
                return !survives(1, u) || !survives(0, u);
            });
            candidates.erase(removed, candidates.end());
            if (old == candidates.size()) break;
            std::cout << " " << candidates.size();
        }
        std::cout << '\n';
        if (!candidates.empty()) {
            auto n = bound;
            for (Key id : candidates) n = std::min(n, decode(id).size());
            std::cout << "minimum " << n << '\n';
        }
        if (list)
            for (Key id : candidates) std::cout << decode(id) << '\n';
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc < 5 || argc > 6 || (argc == 6 && string(argv[5]) != "--list")) {
        std::cerr << "usage: tail_renew base25|230022 mass wait_count copy|closed|escape [--list]\n";
        return 2;
    }
    try {
        Search(argv[1], std::stoi(argv[2]), std::stoi(argv[3]), argv[4]).run(argc == 6);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
