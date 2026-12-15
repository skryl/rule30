// Test every u < 2^bits with u % 4096 == 596 for escape from the five
// residues of Rule30.Center.Nested.Digit at even ticks. See PRIZE_HIT.md.
//
// g++ -std=c++17 -O3 prize_digits.cpp -o /tmp/prize_digits
// /tmp/prize_digits --bits 96

#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>

namespace {
using Ray = unsigned __int128;
using Count = std::uint64_t;

std::string decimal(Ray x) {
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + x % 10));
        x /= 10;
    } while (x);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

// D_n[j] = F^(n-j)(u)[j] for 0 <= j <= n. Given D_(n-2), D_(n-1),
// compute D_n for input bit n equal to zero by a high-to-low XOR scan.
// Setting input bit n to one complements the low n+1 bits of the result.
Ray diagonal(Ray before, Ray last) {
    Ray x = last | (before << 1);
    x ^= x >> 1;
    x ^= x >> 2;
    x ^= x >> 4;
    x ^= x >> 8;
    x ^= x >> 16;
    x ^= x >> 32;
    return x ^ (x >> 64);
}

bool allowed(int d) {
    return d == 1 || d == 2 || d == 4 || d == 5 || d == 8;
}

int digit(Ray a, Ray b, Ray c, Ray d) {
    return static_cast<int>((a & 1) | (b & 2) | (c & 4) | (d & 8));
}

struct Search {
    int bits = 40;
    int through = -1;
    std::array<Count, 64> counts{};
    Count unresolved = 0;
    Ray first_survivor = ~Ray{0};
    int latest = -1;
    Ray witness = 0;

    // All higher input bits are now forced to zero. On the r-th
    // iteration the new pair has at most bits+r and bits+r+1 bits.
    void finish(Ray u, Ray before, Ray last) {
        for (int k = bits / 2 - 1; k <= through; ++k) {
            Ray a = diagonal(before, last);
            Ray b = diagonal(last, a);
            if (!allowed(digit(before, last, a, b))) {
                if (k > latest || (k == latest && u < witness)) {
                    latest = k;
                    witness = u;
                }
                return;
            }
            before = a;
            last = b;
        }
        ++unresolved;
        if (u < first_survivor) first_survivor = u;
    }

    // The new digit at tick n-2 has low bits supplied by the two
    // existing diagonals. Each possible high pair picks exactly one
    // extension of u. First match bit 2, then match bit 3.
    void visit(int n, Ray u, Ray before, Ray last) {
        ++counts[n / 2];
        if (n == bits) {
            finish(u, before, last);
            return;
        }
        int low = static_cast<int>((before & 1) | (last & 2));
        Ray first = diagonal(before, last);
        for (int target = low; target < 16; target += 4) {
            if (!allowed(target)) continue;
            Ray a = first;
            Ray child = u;
            if ((a ^ target) & 4) {
                a ^= (Ray{1} << (n + 1)) - 1;
                child |= Ray{1} << n;
            }
            Ray b = diagonal(last, a);
            if ((b ^ target) & 8) {
                b ^= (Ray{1} << (n + 2)) - 1;
                child |= Ray{1} << (n + 1);
            }
            visit(n + 2, child, a, b);
        }
    }

    bool run() {
        constexpr Ray residue = 596;
        Ray before = 0, last = 0;
        for (int n = 0; n < 12; n += 2) {
            Ray a = diagonal(before, last);
            if ((residue >> n) & 1) a ^= (Ray{1} << (n + 1)) - 1;
            Ray b = diagonal(last, a);
            if ((residue >> (n + 1)) & 1) b ^= (Ray{1} << (n + 2)) - 1;
            if (n >= 2 && !allowed(digit(before, last, a, b))) return false;
            before = a;
            last = b;
        }
        visit(12, residue, before, last);
        Count previous = 1, current = 1;
        for (int n = 12; n <= bits; n += 2) {
            if (counts[n / 2] != current) return false;
            Count next = previous + current;
            previous = current;
            current = next;
        }
        std::cout << "bits=" << bits << " through=" << through
                  << " inputs=" << decimal(Ray{1} << (bits - 12))
                  << " prefix_survivors=" << counts[bits / 2] << '\n';
        if (unresolved) {
            std::cout << "status=unresolved survivors=" << unresolved
                      << " first_survivor=" << decimal(first_survivor) << '\n';
        } else {
            std::cout << "status=complete max_escape=" << latest
                      << " witness=" << decimal(witness) << '\n';
        }
        return true;
    }
};

bool options(int argc, char** argv, Search& search) {
    if (argc % 2 != 1) return false;
    bool set_through = false;
    for (int j = 1; j < argc; j += 2) {
        std::string_view key = argv[j], arg = argv[j + 1];
        int value;
        auto end = arg.data() + arg.size();
        auto result = std::from_chars(arg.data(), end, value);
        if (result.ec != std::errc{} || result.ptr != end) return false;
        if (key == "--bits") {
            search.bits = value;
        } else if (key == "--through") {
            search.through = value;
            set_through = true;
        } else {
            return false;
        }
    }
    if (search.bits < 12 || search.bits > 126 || search.bits % 2) return false;
    int limit = 126 - search.bits / 2;
    if (!set_through) search.through = limit;
    return search.bits / 2 - 1 <= search.through && search.through <= limit;
}
}  // namespace

int main(int argc, char** argv) {
    Search search;
    if (!options(argc, argv, search)) {
        std::cerr << "Usage: " << argv[0] << " [--bits N] [--through K]\n"
                  << "Even 12 <= N <= 126, N/2-1 <= K <= 126-N/2\n";
        return 2;
    }
    if (!search.run()) {
        std::cerr << "Incorrect initial digit or prefix count\n";
        return 1;
    }
}
