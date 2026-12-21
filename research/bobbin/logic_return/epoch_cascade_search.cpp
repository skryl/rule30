// Regenerate the 4,096 programs in BobbinLogicTailPrimeEpochCascadeData.
// One candidate per SIMD bit. The independent check uses orbit_fast on
// ordinary physical rows with both periodic backgrounds included.
#include "../../../native/simd.hpp"
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr char clock_word[] = "200202000202120121212220";
constexpr int length = 27;
using Programs = std::array<U,4096>;

template<class V>
__attribute__((always_inline)) inline void beat(Cell<V> *row) {
    for (int i = 0; i < 24; ++i) {
        row[31].value = clock_word[i] == '2' ? ~V{} : V{};
        row[32].value = clock_word[i] == '1' ? ~V{} : V{};
        int width = 33;
        shrink(row, width);
    }
}

template<class V>
__attribute__((always_inline)) inline int search(Programs &programs) {
    constexpr int lanes = sizeof(V) / sizeof(U), batch = lanes * 64;
    std::array<int,length> indices;
    for (int i = 0; i < length; ++i) indices[i] = i + 2;
    V bits[31]{}, valid;
    int low;
    initialize(bits, indices, low, valid);
    int found = 0;
    for (U base = 0; base < U(1) << length && found < 4096; base += batch) {
        for (int i = low; i < length; ++i)
            bits[indices[i]] = (base >> i) & 1 ? ~V{} : V{};
        V alive = valid;
        U y[8][lanes], z[8][lanes];
        for (int j = 0; j < 8; ++j) {
            // The three input bits are A,B,Y. The last bit Z only
            // contributes itself by XOR, so use Z=0 in the search.
            Cell<V> row[33];
            bits[30] = (j & 1) ? ~V{} : V{};
            bits[29] = (j & 2) ? ~V{} : V{};
            bits[1] = (j & 4) ? ~V{} : V{};
            for (int i = 0; i < 31; ++i) row[i].value = bits[i];
            beat(row);
            alive &= ~row[0].value;
            if (empty_mask(alive)) break;
            const V first = row[1].value;
            beat(row);
            alive &= ~(first ^ row[1].value);
            if (empty_mask(alive)) break;
            std::memcpy(y[j], &first, sizeof(V));
            std::memcpy(z[j], &row[0].value, sizeof(V));
        }
        if (empty_mask(alive)) continue;
        U matches[lanes];
        std::memcpy(matches, &alive, sizeof(V));
        for (int i = 0; i < lanes; ++i) {
            for (U u = matches[i]; u; u &= u-1) {
                const int b = __builtin_ctzll(u);
                int key = 0;
                for (int j = 0; j < 8; ++j) {
                    const int next_y = (y[j][i] >> b) & 1;
                    if (j < 4) key |= next_y << j;
                    const int index = 4 + ((j+1) & 3) + 4*next_y;
                    key |= ((z[j][i] >> b) & 1) << index;
                }
                if (programs[key] != none) continue;
                // Convert from scan order to increasing ray number.
                const U raw = base + 64*i + b;
                U word = 0;
                for (int j = 0; j < length; ++j)
                    word = (word << 1) | ((raw >> j) & 1);
                programs[key] = word;
                ++found;
            }
        }
    }
    return found;
}

int scalar(Programs &p) { return search<U>(p); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) int vector2(Programs &p) { return search<V256>(p); }
__attribute__((target("avx512f"))) int vector512(Programs &p) { return search<V512>(p); }
#else
constexpr auto vector2 = scalar, vector512 = scalar;
#endif
}

int main(int argc, char **argv) {
    std::string backend = argc > 1 ? argv[1] : "auto";
    auto run = simd::select_backend(backend, scalar, vector2, vector512);
    Programs programs;
    programs.fill(simd::none);
    const int count = run(programs);
    std::cerr << backend << " found " << count << " programs\n";
    if (count != 4096) return 1;
    for (auto word : programs) std::cout << word << '\n';
}
