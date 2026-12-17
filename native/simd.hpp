#pragma once

#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define X86_DISPATCH 1
#endif

namespace simd {
using U = std::uint64_t;
constexpr U none = std::numeric_limits<U>::max();

inline bool empty_mask(U a) { return a == 0; }
#ifdef X86_DISPATCH
using V256 = U __attribute__((vector_size(32)));
using V512 = U __attribute__((vector_size(64)));
__attribute__((target("avx2"))) inline bool empty_mask(const V256 &a) {
    return _mm256_testz_si256((__m256i)a, (__m256i)a);
}
__attribute__((target("avx512f"))) inline bool empty_mask(const V512 &a) {
    return !_mm512_test_epi64_mask((__m512i)a, (__m512i)a);
}
#endif

// One independent candidate per bit. Use references and always inline
// the vector operations inside the selected target-specific wrapper.
template<class V, class Indices>
__attribute__((always_inline)) inline void initialize(
        V *bits, const Indices &free_bits, int &low, V &valid) {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    const int n = int(free_bits.size());
    const U count = U(1) << n;
    // Low-order bits of candidate indices repeat unchanged in every batch.
    low = 0;
    for (; low < n && (1 << low) < batch; ++low) {
        U pattern[lanes]{};
        for (int k = 0; k < batch; ++k)
            pattern[k/64] |= U((k >> low) & 1) << (k%64);
        std::memcpy(&bits[free_bits[low]], pattern, sizeof(V));
    }
    valid = ~V{};
    if (count < batch) {
        U mask[lanes]{};
        for (U k = 0; k < count; ++k) mask[k/64] |= U(1) << (k%64);
        std::memcpy(&valid, mask, sizeof(V));
    }
}

template<class V> struct alignas(sizeof(V)) Cell { V value; };

// Trim one cell from each edge. Writing left to right leaves all three
// inputs of the next update available in place.
template<class V>
__attribute__((always_inline)) inline void shrink(Cell<V> *row, int &width) {
    width -= 2;
    for (int i = 0; i < width; ++i)
        row[i].value ^= row[i+1].value | row[i+2].value;
}

template<class Runner>
Runner select_backend(std::string &name, Runner scalar, Runner avx2, Runner avx512) {
#ifdef X86_DISPATCH
    if ((name == "auto" || name == "avx512") &&
        __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("popcnt")) {
        name = "avx512"; return avx512;
    }
    if ((name == "auto" || name == "avx2") &&
        __builtin_cpu_supports("avx2") && __builtin_cpu_supports("popcnt")) {
        name = "avx2"; return avx2;
    }
#else
    (void)avx2; (void)avx512;
#endif
    if (name == "auto" || name == "scalar") { name = "scalar"; return scalar; }
    throw std::invalid_argument("unknown or unsupported backend: " + name);
}
} // namespace simd
