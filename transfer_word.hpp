#pragma once

#include "simd.hpp"

// First data cell is bit zero. Each lane evolves one complete word.
// Carry the old left boundary across limbs before overwriting them.
namespace clock_word {
using simd::U;
template<int words, class V>
__attribute__((always_inline)) inline void tick(V *x, U clock) {
    V left = V{} + clock;
    for (int i = 0; i < words; ++i) {
        const V right = i+1 == words ? V{} : x[i + 1] << 63;
        const V old = x[i];
        x[i] = ((old << 1) | left) ^ (old | (old >> 1) | right);
        left = old >> 63;
    }
}

}  // namespace clock_word
