// Minimum sweeps for 0,2 to become 022,220 on one common phase
// history with one common exit history. No intermediate width cap.
//
// g++ -O3 -std=c++17 -march=native subst_balance_search.cpp -o /tmp/bal
// /tmp/bal
#include <algorithm>
#include <array>
#include <cstring>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

namespace {
using std::string;

struct Entry {
    string pair;
    unsigned horizon = 0;
};

struct Search {
    // A hash only chooses the cache slot. Equality always compares the
    // complete words. Eviction increases work but cannot lose a path.
    std::vector<Entry> cache = std::vector<Entry>(1 << 20);

    bool reaches(const string &word, unsigned remaining) {
        if (word == "022_220") return true;
        if (!remaining) return false;
        auto &old = cache[std::hash<string>{}(word) % cache.size()];
        if (old.horizon >= remaining && old.pair == word) return false;
        // A repeated vertex on the current path is a removable cycle.
        if (old.horizon <= remaining) old = {word, remaining};

        std::array<int, 5> difference{};
        int sign = 1;
        for (char c : word) {
            if (c == '_') sign = -1;
            else difference[c - '0'] += sign;
        }

        // The previous entering cursor supplies a common translation
        // of both current words. Try all five values. The next exits
        // agree precisely when the counts translated to 3 agree mod 5.
        for (int shift = 0; shift < 5; ++shift) {
            if (difference[(8 - shift) % 5] % 5) continue;
            string next;
            next.reserve(word.size() + 4);
            int cursor = 0;
            size_t left = 0;
            for (char c : word) {
                if (c == '_') {
                    left = next.size();
                    next += '_';
                    cursor = 0;
                    continue;
                }
                int d = (c - '0' + shift) % 5;
                if (d == 3) {
                    cursor = (cursor + 1) % 5;
                    continue;
                }
                int offset = d == 0 ? 0 : d == 2 ? 1 : 2;
                next += char('0' + (cursor + offset) % 5);
                if (d == 4) next += char('0' + (cursor + 3) % 5);
            }

            // Prefix containment persists under a common entrance.
            // Suffix containment persists under a common exit. Both
            // contradict the target, and cover empty words too.
            size_t right = next.size() - left - 1;
            size_t n = std::min(left, right);
            if (!std::memcmp(next.data(), next.data() + left + 1, n) ||
                !std::memcmp(next.data() + left - n, next.data() + next.size() - n, n))
                continue;

            // Normalize the first letter to zero. The freely chosen
            // entering phase of this sweep restores any translation.
            int lead = next.front() - '0';
            if (lead) {
                for (char &c : next)
                    if (c != '_') c = char('0' + (c - '0' + 5 - lead) % 5);
            }
            if (reaches(next, remaining - 1)) return true;
        }
        return false;
    }
};
} // namespace

int main() {
    Search solver;
    // The first sweep gives (p,p+1) for arbitrary p.
    if (solver.reaches("0_1", 20)) {
        std::cerr << "Unexpected transfer within 21 sweeps\n";
        return 1;
    }
    if (!solver.reaches("0_1", 21)) {
        std::cerr << "Missing 22-sweep transfer\n";
        return 1;
    }
    std::cout << "Common-history minimum for 0,2 -> 022,220 is 22 sweeps\n";
}
