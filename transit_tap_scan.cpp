// Enumerate finite exteriors. Bit 0 is adjacent to the new strip cell.
// For each exterior, the OR of the first two cells gives that cell's
// toggle. Its XOR over the first return tells whether the period doubles.
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>

using Word = std::uint32_t;

Word next(Word x) { return x ^ ((x >> 1) | (x >> 2)); }

int main(int argc, char** argv) {
    int n = argc == 1 ? 24 : std::atoi(argv[1]);
    if (n < 2 || n > 28) return 1;
    Word size = Word(1) << n;
    std::vector<std::uint8_t> doubles(size, 2);
    for (Word x = 0; x < size; ++x) {
        if (doubles[x] != 2) continue;
        Word y = x;
        Word total = 0;
        do {
            total ^= (y | (y >> 1)) & 1;
            y = next(y);
        } while (y != x);
        do {
            doubles[y] = total;
            y = next(y);
        } while (y != x);
    }
    std::cout << "width    exterior count     doubles    fraction    successive doubles\n";
    std::cout << std::fixed << std::setprecision(7);
    for (int i = 2; i <= n; ++i) {
        Word count = Word(1) << i;
        Word single = 0, both = 0;
        for (Word x = 0; x < count; ++x) {
            single += doubles[x];
            both += doubles[x] & doubles[x >> 1];
        }
        std::cout << std::setw(5) << i << std::setw(18) << count << std::setw(12)
                  << single << std::setw(12) << static_cast<double>(single) / count
                  << std::setw(13) << static_cast<double>(both) / count << '\n';
    }
}
