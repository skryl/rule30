// Check the rank of the six-sweep correction matrix over F5.
// Input is the rows of the transpose, one byte per coordinate, from
// bobbin_logic_return_uniform --columns. Compile with -O3 -march=native.
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#ifdef __AVX2__
#include <immintrin.h>
#endif

namespace {
constexpr int width = 2500;
constexpr int count = 3000;
constexpr int padded = ((width + 31) / 32) * 32;
using Row = std::array<std::uint8_t, padded>;
using Multiples = std::array<Row, 4>;

void add(Row& target, const Row& more, int start) {
#ifdef __AVX2__
    const auto five = _mm256_set1_epi8(5);
    // The parts before the pivot are zero. All byte sums are in [0,8].
    for (int i = (start / 32) * 32; i < padded; i += 32) {
        auto a = reinterpret_cast<__m256i*>(target.data() + i);
        auto b = reinterpret_cast<const __m256i*>(more.data() + i);
        auto sum = _mm256_add_epi8(_mm256_loadu_si256(a), _mm256_loadu_si256(b));
        _mm256_storeu_si256(a, _mm256_min_epu8(sum, _mm256_sub_epi8(sum, five)));
    }
#else
    for (int i = start; i < width; ++i) target[i] = (target[i] + more[i]) % 5;
#endif
}

bool insert(Row& row, std::unique_ptr<Multiples>* basis) {
    constexpr int inverse[] = {0, 1, 3, 2, 4};
    for (int j = 0; j < width; ++j) {
        int u = row[j];
        if (u == 0) continue;
        if (basis[j]) {
            add(row, (*basis[j])[4-u], j);
            continue;
        }
        auto p = std::make_unique<Multiples>();
        for (int k = 1; k <= 4; ++k)
            for (int i = j; i < width; ++i)
                (*p)[k-1][i] = (row[i] * inverse[u] * k) % 5;
        basis[j] = std::move(p);
        return true;
    }
    return false;
}
}

int main() {
    std::array<std::unique_ptr<Multiples>, width> basis{};
    int rank = 0, first = 0;
    for (int j = 1; j <= count; ++j) {
        Row row{};
        if (!std::cin.read(reinterpret_cast<char*>(row.data()), width)) {
            std::cerr << "Incomplete matrix\n";
            return 2;
        }
        for (auto x : row) if (x >= 5) {
            std::cerr << "Invalid residue\n";
            return 2;
        }
        if (rank < width && insert(row, basis.data()) && ++rank == width) first = j;
    }
    if (std::cin.peek() != EOF) {
        std::cerr << "Excess data\n";
        return 2;
    }
    std::cout << "rank " << rank << " of " << width << ", first full at column " << first << '\n';
    return rank == width ? 0 : 1;
}
