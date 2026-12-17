// Numerical certificate for all 26-bit words. Build with
// c++ -std=c++17 -O3 -march=native native/transit_walk.cpp -o transit_walk
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    constexpr unsigned order = 31, width = 26;
    constexpr std::uint64_t words = 1ULL << width;
    constexpr std::uint64_t high = 1ULL << (order - 1);
    std::vector<std::uint64_t> seen(words >> 6);
    std::uint64_t x = 1, period = 0;
    do {
        const std::uint64_t word = x & (words - 1);
        seen[word >> 6] |= 1ULL << (word & 63);
        const auto appended = (x ^ ((x >> 1) | (x >> 2))) & 1;
        x = (x >> 1) | (appended * high);
        ++period;
    } while (x != 1);

    // Multiplication by order permutes the residues when the gcd is 1.
    if (period != 1411571831 || std::gcd(period, order) != 1) return 1;
    for (const auto chunk : seen) {
        if (chunk != ~std::uint64_t(0)) return 2;
    }
    std::cout << "Order " << order << ", period " << period
              << ", all " << words << " words of width " << width << ".\n";
}
