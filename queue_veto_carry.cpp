// Exact clipping in the right-moving frame. At every tick each bit
// sees itself and the next two higher bits. The east exterior is zero.
// The caller supplies increasing physical ages and locates the taps.
#include <cstdint>
#include <iostream>

int main() {
    std::uint64_t lo, hi, end, age = 0;
    if (!(std::cin >> lo >> hi)) return 2;
    while (std::cin >> end) {
        if (end < age) return 2;
        while (age < end) {
            lo ^= (lo >> 1) | (lo >> 2) | (hi << 63) | (hi << 62);
            hi ^= (hi >> 1) | (hi >> 2);
            ++age;
        }
        std::cout << lo << " " << hi << std::endl;
    }
    return 0;
}
