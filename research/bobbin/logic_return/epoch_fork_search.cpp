// Find the literal multiplexer and four robust unary phase programs.
// Each SIMD lane bit is one candidate. Both choices of C use the
// same candidate. The receiver ends at left-moving address 121.
#include "../../../native/simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>

namespace {
using namespace simd;
constexpr int width = 58;  // addresses 64..121

template<class V>
__attribute__((always_inline)) inline void beat(Cell<V> *row) {
    int n = width;
    shrink(row, n);
    for (int j = width-1; j >= 2; --j) row[j].value = row[j-2].value;
}

// Try literals among the first twelve free cells after the selector.
template<class V>
__attribute__((always_inline)) inline bool literal() {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    std::array<int,12> pos;
    std::iota(pos.begin(), pos.end(), 2);
    V bits[width]{}, valid;
    int low;
    initialize(bits, pos, low, valid);
    int table[4096]{};
    for (int base = 0; base < 4096; base += batch) {
        for (int i = low; i < 12; ++i)
            bits[pos[i]] = (base >> i) & 1 ? ~V{} : V{};
        for (int c = 0; c < 2; ++c) {
            Cell<V> row[width];
            for (int i = 2; i < width; ++i) row[i].value = bits[i];
            for (int t = 0; t < 108; ++t) {
                row[0].value = V{};
                row[1].value = ((c ? 37 : 26) >> (t%6)) & 1 ? ~V{} : V{};
                beat(row);
            }
            U masks[lanes];
            std::memcpy(masks, &row[width-1].value, sizeof(V));
            for (int i = 0; i < batch; ++i)
                table[base+i] |= int((masks[i/64] >> (i%64)) & 1) << c;
        }
    }
    for (int v = 0; v < 4096; ++v) {
        if (table[v]) continue;
        for (int i = 0; i < 12; ++i) {
            if ((v >> i) & 1 || table[v | (1<<i)] != 1) continue;
            for (int j = 0; j < 12; ++j) {
                if ((v >> j) & 1 || table[v | (1<<j)] != 2) continue;
                if (table[v | (1<<i) | (1<<j)] != 3) continue;
                std::cout << "fixed " << v << " A " << 66+i << " B " << 66+j << '\n';
                return true;
            }
        }
    }
    return false;
}

// All eastern input cells are initially unknown. A known high on
// either OR input certifies the OR. Search a sample of 29-bit drives
// starting low. Prepend one further low to reach the 30-tick program.
template<class V>
__attribute__((always_inline)) inline bool phases() {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    std::array<int,28> pos;
    std::iota(pos.begin(), pos.end(), 1);
    int low;
    V valid, drive[29]{};
    initialize(drive, pos, low, valid);
    U found[4] = {none, none, none, none};
    for (U block = 0; block < 262144; block += 512) {
        const U start = (block*314159) & ((U(1)<<28)-1);
        for (U base = start; base < start+512; base += batch) {
            for (int i = low; i < 28; ++i)
                drive[pos[i]] = (base >> i) & 1 ? ~V{} : V{};
            V known = valid, out[2];
            for (int c = 0; c < 2; ++c) {
                Cell<V> row[width]{};
                V cert[width]{};
                cert[0] = cert[1] = ~V{};
                for (int t = 0; t < 29+108; ++t) {
                    row[0].value = V{};
                    const V s = t < 29 ? drive[t] :
                        (26 >> ((t-29)%6)) & 1 ? ~V{} : V{};
                    row[1].value = c ? ~s : s;
                    for (int i = width-1; i >= 2; --i)
                        cert[i] = cert[i-2] & ((cert[i-1] & cert[i]) |
                            (row[i-1].value & cert[i-1]) | (row[i].value & cert[i]));
                    beat(row);
                }
                for (int i = 2; i < width; ++i) known &= cert[i];
                out[c] = row[width-1].value;
            }
            for (int f = 0; f < 4; ++f) {
                V ok = known & (f & 1 ? out[0] : ~out[0]) & (f & 2 ? out[1] : ~out[1]);
                U masks[lanes];
                std::memcpy(masks, &ok, sizeof(V));
                for (int i = 0; i < lanes; ++i) if (masks[i]) {
                    const U code = (base+64*i+__builtin_ctzll(masks[i])) << 2;
                    found[f] = std::min(found[f], code);
                }
            }
        }
        if (*std::max_element(found, found+4) != none) {
            std::cout << "drives" << std::hex;
            for (U word : found) std::cout << " 0x" << word;
            std::cout << '\n';
            return true;
        }
    }
    return false;
}

bool scalar() { return literal<U>() && phases<U>(); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) bool vector2() { return literal<V256>() && phases<V256>(); }
__attribute__((target("avx512f"))) bool vector512() { return literal<V512>() && phases<V512>(); }
#else
constexpr auto vector2 = scalar, vector512 = scalar;
#endif
}

int main(int argc, char **argv) {
    std::string name = argc > 1 ? argv[1] : "auto";
    auto run = simd::select_backend(name, scalar, vector2, vector512);
    std::cout << name << ' ';
    return run() ? 0 : 1;
}
