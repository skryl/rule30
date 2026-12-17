// Check every ordinary cycle at orders 31 and 32 in constant working space.
// Build with c++ -std=c++17 -O3 native/transit_cycles.cpp -o transit_cycles
#include <cstdint>
#include <iostream>
#include <numeric>

using U = std::uint64_t;

struct Cycle {
    U minimum;
    U period;
};

constexpr Cycle order31[] = {
    {0, 1},
    {1, 1411571831},
    {6, 340568487},
    {17, 37861138},
    {70, 151572278},
    {74, 173787728},
    {94, 28953128},
    {3402, 1846728},
    {5177, 80733},
    {5874, 1112676},
    {27654, 109872},
    {885866, 1189},
    {996394, 15510},
    {2845657, 1265},
    {15835422, 1082},
    {715827882, 2},
};

constexpr Cycle order32[] = {
    {0, 1},
    {1, 52165939},
    {2, 2239676220},
    {9, 1431856745},
    {18, 237249498},
    {50, 252093417},
    {58, 73354761},
    {258, 615161},
    {266, 5012058},
    {1286, 1611616},
    {17266, 546137},
    {24414, 55221},
    {65273, 340186},
    {65294, 264152},
    {238834, 62676},
    {262574, 26047},
    {809801, 5253},
    {1498734, 1512},
    {1659010, 9888},
    {1745254, 10306},
    {2897606, 3462},
    {3538746, 3513},
    {4493646, 1889},
    {19814646, 1638},
};


template <unsigned k, std::size_t count>
bool verify(const Cycle (&data)[count], U expected_good, U expected_odd) {
    U last = 0, total = 0, good = 0, odd = 0;
    for (const auto [start, p] : data) {
        if (p == 0 || start >= (1ULL << k) || (total && start <= last)) return false;
        last = start;
        const U g = std::gcd<U>(p, k);
        U x = start, parities = 0;
        for (U block = 0; block < p; block += g) {
            for (U i = 0; i < g; ++i) {
                // No earlier return and no state below the minimum.
                if ((block || i) && x <= start) return false;
                parities ^= ((~x) & 1) << i;
                const U y = x >> 1;
                x = y | (((x ^ (y | (y >> 1))) & 1) << (k - 1));
            }
        }
        if (x != start) return false;
        total += p;
        if (parities == (1ULL << g) - 1) good += p;
        if ((p / g) & 1) odd += p;
        if (k == 31 && start == 1 && (g != 1 || parities != 1)) return false;
    }
    if (total != (1ULL << k) || good != expected_good || odd != expected_odd) return false;
    std::cout << "Order " << k << " has " << count << " cycles, " << good
              << " good seeds and " << odd << " seeds with odd strided period.\n";
    return true;
}

int main() {
    if (!verify<31>(order31, 1616270479, 1752223506)) return 1;
    if (!verify<32>(order32, 1810074110, 4294967296)) return 2;
}
