// Search for a terminal on the established Thirty marker.
// Build with c++ -O3 -std=c++20 prime_cutoff.cpp -o /tmp/prime-cutoff
// Example: /tmp/prime-cutoff gate
#include "../../../native/simd.hpp"
#include <algorithm>
#include <iostream>
#include <string_view>

namespace {
using namespace simd;
constexpr char pulse[] = "200212201220";
// Chronological prefix of Thirty.marker from ComplexityThirtyData.lean.
constexpr char edge[] =
    "200212200021221201212020012122202121212121212220212121201212200020200212"
    "002122120021221200202020012200212212121212121202021222202120122201220122"
    "012221200121221212121212120021221200212212002122120000001220121212200122"
    "012202021202021222221212120122020020201220021221200021222021201221200121"
    "202020202020212212012212000122012220122121212121201212212121212020200002"
    "122121212202020202020200121202001212020201220121212012121212200012201221";

enum Kind { Wide, Coupled, Isolated, Gate };
struct Target {
    std::string_view name;
    Kind kind;
    int width, phase, spare, limit;
    U fixed;
};
constexpr Target catalog[] = {
    {"wide", Wide, 28, 1, 2, 32, U(1) << 27},
    {"coupled", Coupled, 24, 8, 2, 20, 0},
    {"isolated", Isolated, 27, 6, 3, 16, 0},
    {"gate", Gate, 29, 7, 1, 8, 0},
};
Target task{};
constexpr int capacity = 29;

// Site zero is the outermost write position. The native runner uses
// one candidate per bit and the same left-to-right update convention.
template<class V> __attribute__((always_inline)) inline void
advance(Cell<V>* cells, char trit) {
    cells[task.width].value = trit == '2' ? ~V{} : V{};
    cells[task.width+1].value = trit == '1' ? ~V{} : V{};
    int size = task.width+2;
    shrink(cells, size);
}

// Invert one quiet tick, using the known pair at the inner boundary.
template<class V> __attribute__((always_inline)) inline void
reverse(Cell<V>* cells, char trit) {
    V a = trit == '2' ? ~V{} : V{}, b = trit == '1' ? ~V{} : V{};
    for (int j = task.width-1; j >= 0; --j) {
        cells[j].value ^= a | b;
        b = a;
        a = cells[j].value;
    }
}

template<class V> __attribute__((always_inline)) inline void
accept(V& alive, const Cell<V>* x, bool high, int variant) {
    const V desired = high ? ~V{} : V{};
    const V a = x[0].value, b = x[1].value, c = x[2].value;
    switch (task.kind) {
    case Wide: alive &= ~(a ^ desired); break;
    case Coupled: alive &= a & ((b | c) ^ desired); break;
    case Isolated: alive &= ~(a ^ desired) & ~b; break;
    case Gate: alive &= a & (variant ? b : ~b) & (c ^ desired); break;
    }
}

template<class V> __attribute__((always_inline)) inline int search() {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    const int variants = (task.kind == Gate) ? 2 : 1;
    std::vector<int> free;
    for (int j = task.width-1; j >= variants; --j) free.push_back(j);
    V bits[capacity]{}, valid;
    int low;
    initialize(bits, free, low, valid);
    const U end = U(1) << free.size();
    Cell<V> field[capacity+2], work[capacity+2];
    for (U base = 0; base < end; base += batch) {
        for (int j = low; j < int(free.size()); ++j)
            bits[free[j]] = (base >> j & 1) ? ~V{} : V{};
        bits[0] = task.fixed ? ~V{} : V{};
        V alive = valid;
        for (int d = 0; d < variants && !empty_mask(alive); ++d) {
            if (variants == 2) bits[1] = d ? ~V{} : V{};
            for (int j = 0; j < task.width; ++j) field[j].value = work[j].value = bits[j];
            for (int t = 0; t < task.phase; ++t) advance(work, pulse[t]);
            accept(alive, work, true, d);
            for (int m = 0; m <= task.spare+task.limit && !empty_mask(alive); ++m) {
                if (m)
                    for (int t = 11; t >= 0; --t) reverse(field, pulse[t]);
                for (int j = 0; j < task.width; ++j) work[j] = field[j];
                for (int t = 0; t < 12*m+task.phase; ++t) advance(work, edge[t]);
                accept(alive, work, m <= task.spare, d);
            }
        }
        if (empty_mask(alive)) continue;
        U words[lanes];
        std::memcpy(words, &alive, sizeof(V));
        int j = 0;
        while (!words[j]) ++j;
        const U result = task.fixed | (base + 64*j + __builtin_ctzll(words[j]));
        std::cout << task.name << " 0x" << std::hex << result;
        if (variants == 2) std::cout << " 0x" << (result | (U(1) << 27));
        std::cout << "\n";
        return 0;
    }
    return 1;
}
int scalar() { return search<U>(); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) int avx2() { return search<V256>(); }
__attribute__((target("avx512f"))) int avx512() { return search<V512>(); }
#else
int avx2() { return scalar(); }
int avx512() { return scalar(); }
#endif
} // namespace

int main(int argc, char** argv) try {
    if (argc == 2 || argc == 3) {
        for (auto t : catalog) {
            if (t.name != argv[1]) continue;
            task = t;
            std::string engine = argc == 3 ? argv[2] : "auto";
            auto run = select_backend(engine, scalar, avx2, avx512);
            std::cerr << engine << "\n";
            return run();
        }
    }
    std::cerr << "usage: prime-cutoff wide|coupled|isolated|gate [backend]\n";
    return 2;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 2;
}
