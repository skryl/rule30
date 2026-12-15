// Exhaust all low-phase alternating prefixes up to a given left width.
// Generate exactly the right words allowed by a finite driven strip.
// The far exterior bit is arbitrary at every tick. See PRIZE_HIT.md.
//
// g++ -std=c++17 -O3 prize_channel_search.cpp -o /tmp/prize_channel_search
// /tmp/prize_channel_search --width 20 --pairs 100 --extra 40

#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace {
using Word = std::uint64_t;
using Count = unsigned __int128;
using Mask = std::vector<unsigned>;
using Table = std::vector<std::array<int, 2>>;

std::string decimal(Count x) {
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + x % 10));
        x /= 10;
    } while (x);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

struct Hash {
    std::size_t operator()(const Mask& a) const {
        std::size_t h = 0;
        for (unsigned x : a) h = (h ^ x) * 1099511628211ULL;
        return h;
    }
};

// A state is the set of possible right strips at the next low tick.
// Read the low bit, then take both ticks with independent exterior bits.
Table channel(int width) {
    unsigned size = 1u << width;
    auto step = [size](unsigned v, unsigned center, unsigned exterior) {
        unsigned x = v | (exterior * size);
        return (((x << 1) | center) ^ (x | (x >> 1))) & (size - 1);
    };
    std::vector<std::array<unsigned, 4>> successors(size);
    for (unsigned v = 0; v < size; ++v) {
        for (unsigned x = 0; x < 4; ++x)
            successors[v][x] = step(step(v, 0, x & 1), 1, x >> 1);
    }

    std::unordered_map<Mask, int, Hash> ids;
    std::vector<const Mask*> pending;
    auto intern = [&](Mask&& key) {
        if (key.empty()) return -1;
        std::sort(key.begin(), key.end());
        auto [it, fresh] = ids.emplace(std::move(key), static_cast<int>(ids.size()));
        if (fresh) pending.push_back(&it->first);
        return it->second;
    };
    Mask all(size);
    std::iota(all.begin(), all.end(), 0u);
    intern(std::move(all));
    std::vector<std::size_t> seen(size);
    Table result;
    for (std::size_t i = 0; i < pending.size(); ++i) {
        std::array<int, 2> row{};
        for (unsigned b = 0; b < 2; ++b) {
            Mask key;
            std::size_t stamp = 2*i + b + 1;
            for (unsigned v : *pending[i]) {
                if ((v & 1) != b) continue;
                for (unsigned w : successors[v]) {
                    if (seen[w] == stamp) continue;
                    seen[w] = stamp;
                    key.push_back(w);
                }
            }
            row[b] = intern(std::move(key));
        }
        result.push_back(row);
    }
    return result;
}

// Each right response excludes adjacent ones, so even 128 samples
// have fewer than 2^128 words.
Count prefix_count(const Table& table, int pairs) {
    std::vector<Count> counts(table.size());
    counts[0] = 1;
    for (int i = 0; i < pairs; ++i) {
        std::vector<Count> next(table.size());
        for (std::size_t j = 0; j < table.size(); ++j) {
            for (int state : table[j]) {
                if (state >= 0) next[state] += counts[j];
            }
        }
        counts.swap(next);
    }
    return std::accumulate(counts.begin(), counts.end(), Count{0});
}

constexpr int limbs = 5;
using Ray = std::array<Word, limbs>;

// With input bit n = 0, diagonal n is the high-to-low cumulative XOR
// of D_(n-1) OR (D_(n-2) << 1). Scan each word, then carry between words.
Ray diagonal(const Ray& before, const Ray& last) {
    Ray x;
    for (int i = 0; i < limbs; ++i) {
        Word v = last[i] | (before[i] << 1);
        if (i) v |= before[i-1] >> 63;
        v ^= v >> 1;
        v ^= v >> 2;
        v ^= v >> 4;
        v ^= v >> 8;
        v ^= v >> 16;
        x[i] = v ^ (v >> 32);
    }
    for (int i = limbs-2; i >= 0; --i) x[i] ^= Word{0} - (x[i+1] & 1);
    return x;
}

struct Search {
    int width = 14;
    int pairs = 32;
    int extra = 24;
    Table table;
    std::array<Ray, 256> masks{};
    Count prefixes = 0;
    Count unresolved = 0;
    int longest = 0;
    std::string word, witness;

    // Flipping the new input bit complements the whole diagonal.
    // The prescribed parity is its low bit (Digits.diagonal_flip).
    Ray forced(const Ray& before, const Ray& last, int n, int parity) const {
        Ray out = diagonal(before, last);
        Word flip = Word{0} - ((out[0] ^ parity) & 1);
        for (int i = 0; i < limbs; ++i) out[i] ^= masks[n][i] & flip;
        return out;
    }

    void finish(int state, Ray before, Ray last) {
        ++prefixes;
        int n = pairs;
        for (; n < pairs + extra; ++n) {
            Ray low = diagonal(before, last);
            state = table[state][!(low[0] & 1)];
            if (state < 0) break;
            Ray high = diagonal(last, low);
            if (!(high[0] & 1)) break;
            before = low;
            last = high;
        }
        if (n == pairs + extra) ++unresolved;
        if (n > longest) {
            longest = n;
            witness = word;
        }
    }

    void visit(int k, int state, const Ray& before, const Ray& last) {
        if (k == pairs) {
            finish(state, before, last);
            return;
        }
        for (int b = 0; b < 2; ++b) {
            int next = table[state][b];
            if (next < 0) continue;
            word[k] = static_cast<char>('0' + b);
            Ray low = forced(before, last, 2*k, 1-b);
            Ray high = forced(last, low, 2*k+1, 1);
            visit(k + 1, next, low, high);
        }
    }

    bool run() {
        table = channel(width);
        word.resize(pairs);
        Ray mask{};
        for (int n = 0; n < 256; ++n) {
            mask[n / 64] |= Word{1} << (n % 64);
            masks[n] = mask;
        }
        Count expected = prefix_count(table, pairs);
        visit(0, 0, {}, {});
        if (prefixes != expected) return false;
        std::cout << "width=" << width << " pairs=" << pairs << " extra=" << extra
                  << " states=" << table.size() << " prefixes=" << decimal(prefixes) << '\n';
        if (unresolved)
            std::cout << "status=unresolved survivors=" << decimal(unresolved);
        else
            std::cout << "status=complete max_pairs=" << longest;
        std::cout << " response_prefix=" << witness << '\n';
        return true;
    }
};

bool options(int argc, char** argv, Search& search) {
    if (argc % 2 != 1) return false;
    for (int j = 1; j < argc; j += 2) {
        std::string_view key = argv[j], arg = argv[j + 1];
        int value;
        auto end = arg.data() + arg.size();
        auto result = std::from_chars(arg.data(), end, value);
        if (result.ec != std::errc{} || result.ptr != end) return false;
        if (key == "--width") search.width = value;
        else if (key == "--pairs") search.pairs = value;
        else if (key == "--extra") search.extra = value;
        else return false;
    }
    // After the input runs out each extra pair needs at most one
    // additional bit of diagonal storage.
    return 1 <= search.width && search.width <= 22 &&
           1 <= search.pairs && search.pairs <= 128 &&
           1 <= search.extra && search.extra <= 64*limbs - 2*search.pairs;
}
}  // namespace

int main(int argc, char** argv) {
    Search search;
    if (!options(argc, argv, search)) {
        std::cerr << "Usage: " << argv[0] << " [--width W] [--pairs P] [--extra E]\n"
                  << "1 <= W <= 22, 1 <= P <= 128, 1 <= E <= 320-2P\n";
        return 2;
    }
    if (!search.run()) {
        std::cerr << "Prefix count disagrees with transition table\n";
        return 1;
    }
}
