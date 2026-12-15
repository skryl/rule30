// Enumerate all positive z < 2^bits whose first multiple of four under
// F(z) = (z >> 1) ^ (z | (z << 1)) might be late. See PRIZE_HIT.md.
//
// g++ -std=c++17 -O3 prize_hit.cpp -o /tmp/prize_hit
// /tmp/prize_hit --bits 39 --ticks 126

#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>

namespace {
using Word = std::uint64_t;
using Ray = unsigned __int128;

// A low-two-bit test at tick t depends only on initial bits 0..t+1.
// Dropping overflow above bit 127 is harmless through tick 126.
Ray advance(Ray z) {
    return (z >> 1) ^ (z | (z << 1));
}

struct Search {
    int bits = 20;
    int ticks = 126;
    std::array<Word, 64> prefixes{};
    Word unresolved = 0;
    Word smallest_unresolved = std::numeric_limits<Word>::max();
    int latest = -1;
    Word witness = 0;

    void finish(Word z, Ray state) {
        int t = bits - 1;
        while ((state & 3) && t < ticks) {
            state = advance(state);
            ++t;
        }
        if (state & 3) {
            ++unresolved;
            if (z < smallest_unresolved) smallest_unresolved = z;
        } else if (t > latest || (t == latest && z < witness)) {
            latest = t;
            witness = z;
        }
    }

    // Invariant: z < 2^n, state = F^(n-1)(z) modulo discarded high
    // bits, and the first n parities have no consecutive zeroes.
    void visit(int n, Word z, Ray state) {
        ++prefixes[n];
        if (n == bits) {
            if (z != 0) finish(z, state);
            return;
        }

        // Adding 2^n flips only the last sample in the length-(n+1)
        // parity word (Rule30.Center.Survivors.triangular).
        Ray low = advance(state);
        if ((state & 1) || (low & 1)) visit(n + 1, z, low);
        if ((state & 1) || !(low & 1)) {
            Word high = z + (Word{1} << n);
            Ray other = high;
            for (int t = 0; t < n; ++t) other = advance(other);
            visit(n + 1, high, other);
        }
    }

    bool run() {
        visit(1, 0, 0);
        visit(1, 1, 1);
        // Cross-check each level against the proved Fibonacci formula.
        Word previous = 1, current = 2;
        for (int n = 1; n <= bits; ++n) {
            if (prefixes[n] != current) {
                std::cerr << "Incorrect prefix count at depth " << n << '\n';
                return false;
            }
            Word next = previous + current;
            previous = current;
            current = next;
        }
        std::cout << "bits=" << bits << " ticks=" << ticks
                  << " positives=" << ((Word{1} << bits) - 1)
                  << " prefix_survivors=" << prefixes[bits] << '\n';
        if (unresolved) {
            std::cout << "status=unresolved survivors=" << unresolved
                      << " first_survivor=" << smallest_unresolved << '\n';
        } else {
            std::cout << "status=complete max_hit=" << latest
                      << " witness=" << witness << '\n';
        }
        return true;
    }
};

bool parse(std::string_view arg, int& value) {
    const auto end = arg.data() + arg.size();
    auto result = std::from_chars(arg.data(), end, value);
    return result.ec == std::errc{} && result.ptr == end;
}

bool options(int argc, char** argv, Search& search) {
    if (argc % 2 != 1) return false;
    for (int j = 1; j < argc; j += 2) {
        std::string_view option = argv[j];
        if (option == "--bits") {
            if (!parse(argv[j + 1], search.bits)) return false;
        } else if (option == "--ticks") {
            if (!parse(argv[j + 1], search.ticks)) return false;
        } else {
            return false;
        }
    }
    return 1 <= search.bits && search.bits <= 63 &&
           search.bits - 1 <= search.ticks && search.ticks <= 126;
}
}  // namespace

int main(int argc, char** argv) {
    Search search;
    if (!options(argc, argv, search)) {
        std::cerr << "Usage: " << argv[0] << " [--bits N] [--ticks T]\n"
                  << "1 <= N <= 63, N-1 <= T <= 126\n";
        return 2;
    }
    return search.run() ? 0 : 1;
}
