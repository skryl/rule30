// Necessary fixed-clock test for simultaneous paths, including empty controllers.
// Each normalized letter acts as a permutation on a tuple of cursor histories.
// The MITM stage joins short histories. Every match is replayed on the full ones.
#include "tail_lane.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using Word = std::uint64_t;
using Index = std::uint32_t;

struct Table {
    struct Entry { int next[5]{}, prev[5]{}; };
    int width, size = 1;
    std::vector<Entry> entries;

    explicit Table(int w) : width(w), entries(1) {
        // Sweep one letter at the first cursor. Its children act on
        // the remaining tuple using the table for one fewer sweep.
        const string rule[] = {"0", "2", "1", "", "23"};
        for (int layer = 0; layer < w; ++layer) {
            size *= 5;
            std::vector<Entry> fresh(size);
            for (int i = 0; i < size; ++i) for (int x = 0; x < 5; ++x) {
                int low = i % 5, high = i / 5;
                for (char c : rule[x])
                    high = entries[high].next[(low + c - '0') % 5];
                int j = high * 5 + (low + (x == 3)) % 5;
                fresh[i].next[x] = j;
                fresh[j].prev[x] = i;
            }
            entries.swap(fresh);
        }
    }

    int read(const string &s) const {
        int p = 0;
        // Position zero was already accounted for by the root shift.
        for (int i = width; i > 0; --i) p = 5 * p + s[i] - '0';
        return p;
    }
};

struct Record { Word key; Index code, next; };
struct Query { int a, b, c; };

struct Solver {
    int limit, split, bits;
    bool strip;
    std::array<int, 3> shift{};
    Table table;
    std::vector<Index> buckets;
    std::vector<Record> records;
    std::array<string, 3> from, to;
    std::array<Word, 24> powers{};
    Word matches = 0, hits = 0;

    Solver(bool all, int n, int w)
        : limit(n), split(n / 2), bits(std::min(25, 2 * split + 4)), strip(all),
          table(w), buckets(1u << bits) {
        powers[0] = 1;
        for (int i = 1; i <= limit; ++i) powers[i] = 5 * powers[i - 1];
        records.reserve(5 * powers[split] / 4 + 2);
        records.push_back({});
    }

    Query read(const std::array<string, 3> &s) const {
        return {table.read(s[0]), table.read(s[2]), strip ? table.read(s[1]) : 0};
    }

    void replay(int n, Word code) {
        ++matches;
        string word;
        for (int i = 0; i < n; ++i, code /= 5) word += char('0' + code % 5);
        for (int i : {0, 2, 1}) {
            if (!strip && i == 1) continue;
            string u = word, v;
            for (char &c : u) c = char('0' + (c - '0' + shift[i]) % 5);
            for (std::size_t j = 1; j < from[i].size(); ++j) {
                int p = from[i][j] - '0';
                int q = int((p + std::count(u.begin(), u.end(), '3')) % 5);
                if (q != to[i][j] - '0') return;
                lane::sweep(v, u, p);
                u.swap(v);
            }
        }
        std::cout << "hit " << n << " " << (n ? word : "-") << '\n';
        ++hits;
    }

    template<bool back>
    void visit(Query p, int length, Word code) {
        Word key = (Word(p.a) * table.size + p.b) * table.size + p.c;
        auto &head = buckets[(key * 11400714819323198485ull) >> (64 - bits)];
        if constexpr (!back) {
            records.push_back({key, Index(code), head});
            head = Index(records.size() - 1);
        } else {
            for (Index i = head; i; i = records[i].next) {
                const auto &r = records[i];
                if (r.key != key) continue;
                int m = 0;
                while (m < split && powers[m + 1] <= r.code) ++m;
                if (length && m < split) continue;  // unique split for short words
                replay(m + length, r.code - powers[m] + code * powers[m]);
            }
        }
        if (length == (back ? limit - split : split)) return;
        const auto &u = table.entries[p.a], &v = table.entries[p.b], &s = table.entries[p.c];
        for (int d = 0; d < 5; ++d) {
            int a = (d + shift[0]) % 5, b = (d + shift[2]) % 5;
            int c = (d + shift[1]) % 5;
            if constexpr (back)
                visit<true>({u.prev[a], v.prev[b], strip ? s.prev[c] : 0},
                            length + 1, code * 5 + d);
            else
                // Forward code includes 5^length to retain leading zeroes.
                visit<false>({u.next[a], v.next[b], strip ? s.next[c] : 0},
                             length + 1, code + (d + 4) * powers[length]);
        }
    }

    void run(bool pair) {
        int delta = -1;
        for (int i = 0; i < 3; ++i) {
            if (pair && i == 1) continue;  // reuse the two-lane scale layout
            if (!(std::cin >> from[i] >> to[i]) || from[i].size() != to[i].size() ||
                from[i].size() <= std::size_t(table.width) ||
                (from[i] + to[i]).find_first_not_of("01234") != string::npos)
                throw std::invalid_argument("invalid cursor histories");
            if (!pair && (from[i][0] != '1' + i || to[i][0] != '2' + i))
                throw std::invalid_argument("expected valuation phase pairs");
            shift[i] = from[i][0] - '0';
            int step = (to[i][0] + 5 - from[i][0]) % 5;
            if (delta >= 0 && delta != step)
                throw std::invalid_argument("inconsistent first cursor shifts");
            delta = step;
        }
        visit<false>(read(from), 0, 1);
        visit<true>(read(to), 0, 0);
        std::cout << "mass " << limit << " matches " << matches << " hits " << hits << '\n';
    }
};
}  // namespace

int main(int argc, char **argv) try {
    if (argc != 4) throw std::invalid_argument("usage: tail_meet strip|scale|pair mass width");
    string mode = argv[1];
    if (mode != "scale" && mode != "strip" && mode != "pair") throw std::invalid_argument("unknown mode");
    int n = std::stoi(argv[2]), w = std::stoi(argv[3]);
    if (n < 0 || n > 23 || w < 1 || w > 9)
        throw std::invalid_argument("expected mass 0..23 and width 1..9");
    Solver(mode == "strip", n, w).run(mode == "pair");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
