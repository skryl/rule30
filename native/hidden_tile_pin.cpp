// Reverse the timing stripe for a population test or the next comparison.
// A SIMD diagonal consists of one cell group per consecutive inverse tick.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using Index = std::int64_t;
using Byte = std::uint8_t;
using TableWord = std::uint16_t;

// The local inverse is b = y XOR (a OR c). The two carried bits
// are the preceding reconstructed cells, newest in the low bit.
template<unsigned bits, class T>
constexpr auto inverse() {
    std::array<T, 4 << bits> table{};
    for (unsigned w = 0; w < table.size(); ++w) {
        unsigned state = w >> bits, value = 0;
        for (unsigned i = 0; i < bits; ++i) {
            unsigned b = ((w >> i) & 1) ^ (state != 0);
            value |= b << i;
            state = (state * 2 + b) & 3;
        }
        table[w] = (state << bits) | value;
    }
    return table;
}

// Scalar sweep. Also handles the incomplete last group of inverse ticks.
template<unsigned bits, class T>
void sweep(T *v, Index len, unsigned state) {
    static const auto table = inverse<bits, T>();
    constexpr unsigned mask = (1u << bits) - 1;
    unsigned carry = state << bits;
    for (Index j = 0; j < len; ++j) {
        unsigned z = table[carry | v[j]];
        v[j] = z & mask;
        carry = z & ~mask;
    }
}

#ifdef X86_DISPATCH
// On diagonal d, lane k writes column d-k of step k. Both its carry
// (lane k) and its input (lane k-1) come from the preceding diagonal.
// The boundary clock replaces the carry for column zero of each step.
// The final lane finishes 63 columns behind the input, safe in place.
__attribute__((target("avx512f,avx512bw,avx512vbmi")))
void block512(Byte *v, Index len, const Byte *clock) {
    constexpr auto table = inverse<4, Byte>();
    const auto lut = _mm512_loadu_si512(table.data());
    alignas(64) Byte indices[64];
    for (unsigned i = 0; i < 64; ++i) indices[i] = (i + 63) % 64;
    const auto rotate = _mm512_load_si512(indices);
    const auto states = _mm512_loadu_si512(clock);
    auto z = _mm512_setzero_si512();
    for (Index d = 0; d < len + 63; ++d) {
        auto in = _mm512_permutexvar_epi8(rotate, z);
        in = _mm512_mask_set1_epi8(in, 1, d < len ? v[d] : 0);
        if (d < 64) z = _mm512_mask_mov_epi8(z, std::uint64_t{1} << d, states);
        auto index = _mm512_ternarylogic_epi32(_mm512_set1_epi8(-16), z, in, 0xca);
        z = _mm512_permutexvar_epi8(index, lut);
        if (d >= 63) {
            auto top = _mm512_maskz_extracti32x4_epi32(15, z, 3);
            v[d-63] = _mm_extract_epi8(top, 15) & 15;
        }
    }
}

// Two cells per lane give a table of just sixteen entries for vpshufb.
__attribute__((target("avx2")))
void block256(Byte *v, Index len, const Byte *clock) {
    constexpr auto table = inverse<2, Byte>();
    const auto lut = _mm256_broadcastsi128_si256(
        _mm_loadu_si128(reinterpret_cast<const __m128i *>(table.data())));
    const auto states = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(clock));
    alignas(32) Byte indices[32];
    for (unsigned i = 0; i < 32; ++i) indices[i] = i;
    const auto rank = _mm256_load_si256(reinterpret_cast<const __m256i *>(indices));
    auto z = _mm256_setzero_si256();
    for (Index d = 0; d < len + 31; ++d) {
        auto in = _mm256_alignr_epi8(z, _mm256_permute2x128_si256(z, z, 1), 15);
        in = _mm256_insert_epi8(in, d < len ? v[d] : 0, 0);
        if (d < 32)
            z = _mm256_blendv_epi8(z, states, _mm256_cmpeq_epi8(rank, _mm256_set1_epi8(d)));
        auto index = _mm256_or_si256(_mm256_and_si256(z, _mm256_set1_epi8(12)),
                                    _mm256_and_si256(in, _mm256_set1_epi8(3)));
        z = _mm256_shuffle_epi8(lut, index);
        if (d >= 31) v[d-31] = _mm256_extract_epi8(z, 31) & 3;
    }
}
#endif

template<unsigned bits, unsigned lanes, class T, class Block>
std::string reverseStripe(Index ticks, const std::string &clock, const std::string &target,
                          Index phase, Block block) {
    const Index count = target.size(), n = count + 3*ticks;
    std::vector<T> cells((n + bits - 1) / bits);
    for (Index i = 0; i < count; ++i)
        cells[i / bits] |= unsigned(target[count-1-i] - '0') << (i % bits);
    // Extending the alternating tail for a whole batch is exact. After at most
    // three alternating inputs, every incoming pair gives the same
    // reversed stripe, and each inverse tick exchanges its two phases.
    auto fill = [&](Index u, Index steps) {
        for (Index i = count + 3*u; i < count + 3*(u+steps); ++i) {
            cells[i / bits] &= ~(1u << (i % bits));
            cells[i / bits] |= unsigned(((u ^ i) % 2) == phase) << (i % bits);
        }
    };
    auto state = [&](Index u) { return clock[(ticks-1-u) % clock.size()] - '0'; };
    Index u = 0;
    if constexpr (lanes > 1) {
        Byte boundary[lanes];
        for (; u + lanes <= ticks; u += lanes) {
            for (unsigned k = 0; k < lanes; ++k)
                boundary[k] = state(u+k) << bits;
            fill(u, lanes);
            block(cells.data(), (count + 3*(u+lanes) + bits-1) / bits, boundary);
        }
    }
    for (; u < ticks; ++u) {
        fill(u, 1);
        sweep<bits>(cells.data(), (count + 3*(u+1) + bits-1) / bits, state(u));
    }

    std::string out(n, '0');
    for (Index i = 0; i < n; ++i)
        out[n-1-i] += char((cells[i / bits] >> (i % bits)) & 1);
    return out;
}
}  // namespace

int main(int argc, char **argv) {
    std::string backend = "auto";
    if (argc >= 3 && std::string(argv[argc-2]) == "--backend") {
        backend = argv[argc-1];
        argc -= 2;
    }
    const bool difference = argc == 2 && std::string(argv[1]) == "--difference";
    const bool load = argc == 2 && std::string(argv[1]) == "--load";
    if (argc > 1 && !difference && !load) {
        std::cerr << "usage: hidden_tile_pin [--difference | --load] [--backend auto|avx512|avx2|scalar]\n";
        return 1;
    }
    Index ticks;
    std::string clock, target = difference ? "10000010" : "01111111";
    if (!(std::cin >> ticks >> clock) || ticks < 0 ||
        (clock.size() != 17 && !(load && (clock.size() == 2 || clock.size() == std::size_t(ticks)))) ||
        clock.find_first_not_of("0123") != std::string::npos ||
        (load && !(std::cin >> target)) || target.find_first_not_of("01") != std::string::npos ||
        target.size() > std::size_t(std::numeric_limits<Index>::max() - 32) ||
        ticks > (std::numeric_limits<Index>::max() - 32 - Index(target.size())) / 3) {
        std::cerr << "Expected a duration, clock in base four and binary target in load mode\n";
        return 1;
    }
    // In --load mode the westernmost target site is even, with the first
    // stripe bit (at the site immediately west of that) equal to zero.
    const Index phase = load ? 1 - Index(target.size()) % 2 : difference;
#ifdef X86_DISPATCH
    if ((backend == "auto" || backend == "avx512") &&
        __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
        __builtin_cpu_supports("avx512vbmi")) {
        std::cout << reverseStripe<4, 64, Byte>(ticks, clock, target, phase, block512) << '\n';
        return 0;
    }
    if ((backend == "auto" || backend == "avx2") && __builtin_cpu_supports("avx2")) {
        std::cout << reverseStripe<2, 32, Byte>(ticks, clock, target, phase, block256) << '\n';
        return 0;
    }
#endif
    if (backend == "auto" || backend == "scalar") {
        std::cout << reverseStripe<12, 1, TableWord>(ticks, clock, target, phase, nullptr) << '\n';
        return 0;
    }
    std::cerr << "unknown or unsupported backend: " << backend << '\n';
    return 1;
}
