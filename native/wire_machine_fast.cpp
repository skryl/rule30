// Search for packets acting on a set of candidate state words. This is a
// candidate generator. wire_machine_search.py checks the unread-wire seam.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>

namespace {
using namespace simd;
const std::string short_tile = "00001000111000";
const std::string long_tile = short_tile + "111111";
struct alignas(64) Row { U bits[9]{}; };

// Bit 0 is the leftmost site in moving coordinates. The final word is a
// lookahead sentinel. Sites past the known prefix can take arbitrary values.
inline U step3(U x) {
    for (int i = 0; i < 3; ++i) x ^= (x >> 1) | (x >> 2);
    return x;
}

std::array<int, 64> loss;
void initialize_loss() {
    for (int i = 0; i < 64; ++i) {
        U changes = 0;
        for (int extra = 0; extra < 64; ++extra)
            changes |= step3(i + 64 * extra) ^ step3(i);
        // The last six input sites are the only known positions whose
        // outputs could depend on the six arbitrary sites just beyond.
        loss[i] = 6 - std::min(6, __builtin_ctzll(changes | 64));
    }
}

void scalar(Row &row) {
    for (int t = 0; t < 3; ++t)
        for (int i = 0; i < 8; ++i) {
            U x = row.bits[i], y = row.bits[i+1];
            row.bits[i] ^= (x >> 1) | (y << 63) | (x >> 2) | (y << 62);
        }
}

#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(Row &row) {
    auto *words = reinterpret_cast<__m256i *>(row.bits);
    __m256i x = _mm256_load_si256(words), y = _mm256_load_si256(words+1);
    for (int t = 0; t < 3; ++t) {
        // Across 128-bit boundaries, bring down one 64-bit lookahead lane.
        __m256i lx = _mm256_alignr_epi8(_mm256_permute2x128_si256(x, y, 0x21), x, 8);
        __m256i ly = _mm256_alignr_epi8(_mm256_permute2x128_si256(y, y, 0x81), y, 8);
        x ^= _mm256_srli_epi64(x, 1) | _mm256_srli_epi64(x, 2) |
             _mm256_slli_epi64(lx, 63) | _mm256_slli_epi64(lx, 62);
        y ^= _mm256_srli_epi64(y, 1) | _mm256_srli_epi64(y, 2) |
             _mm256_slli_epi64(ly, 63) | _mm256_slli_epi64(ly, 62);
    }
    _mm256_store_si256(words, x);
    _mm256_store_si256(words+1, y);
}
__attribute__((target("avx512f"))) void avx512(Row &row) {
    V512 x;
    std::memcpy(&x, row.bits, sizeof(x));
    for (int t = 0; t < 3; ++t) {
        V512 y = V512(_mm512_maskz_alignr_epi64(0x7f, __m512i(x), __m512i(x), 1));
        x ^= (x >> 1) | (y << 63) | (x >> 2) | (y << 62);
    }
    std::memcpy(row.bits, &x, sizeof(x));
}
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

U pack(const std::string &s) {
    U x = 0;
    for (std::size_t i = 0; i < s.size(); ++i) {
        if (s[i] != '0' && s[i] != '1') throw std::invalid_argument("nonbinary word");
        x |= U(s[i] - '0') << i;
    }
    return x;
}

void append(Row &row, int n, U word) {
    int i = n/64, r = n%64;
    row.bits[i] |= word << r;
    if (r) row.bits[i+1] |= word >> (64-r);
}

int last_six(const Row &row, int n) {
    int i = (n-6)/64, r = (n-6)%64;
    U x = row.bits[i] >> r;
    if (r > 58) x |= row.bits[i+1] << (64-r);
    return x & 63;
}

int number(const std::string &s) {
    std::size_t n;
    int x = std::stoi(s, &n);
    if (n != s.size() || x < 0) throw std::invalid_argument("expected nonnegative integer");
    return x;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc < 7) throw std::invalid_argument(
        "usage: wire_machine_fast width ticks radius backend state0 state1 [state2 ...]");
    const int width = number(argv[1]), ticks = number(argv[2]), radius = number(argv[3]);
    if (width < 14 || width > 420 || ticks < 12 || ticks > 480 || ticks%12 ||
        radius > 1 || ticks <= 12*radius)
        throw std::invalid_argument("width 14..420, ticks a multiple of 12 up to 480, "
                                    "radius 0 or 1, ticks > 12*radius");
    std::string name = argv[4];
    auto kernel = select_backend(name, scalar, avx2, avx512);
    const int w = std::strlen(argv[5]);
    if (w < 6 || w > 63) throw std::invalid_argument("state width must be 6..63");
    std::vector<U> states;
    for (int i = 5; i < argc; ++i) {
        if (int(std::strlen(argv[i])) != w) throw std::invalid_argument("unequal state widths");
        U x = pack(argv[i]);
        if (std::find(states.begin(), states.end(), x) != states.end())
            throw std::invalid_argument("duplicate state");
        states.push_back(x);
    }
    const U mask = (U(1) << w) - 1;
    const U a = pack(short_tile), b = pack(long_tile);
    initialize_loss();
    std::vector<int> images(states.size() * (1+2*radius));
    std::cout << "{\"backend\":\"" << name << "\",\"matches\":[";
    U tested = 0;
    bool comma = false;
    for (int k = (width+19)/20; k <= width/14; ++k) {
        // A k-tile packet has width 14k + 6 (number of B tiles).
        if ((width-14*k)%6) continue;
        const int ones = (width-14*k)/6;
        // Gosper's successor enumerates exactly the masks of this weight.
        for (U word = (U(1)<<ones)-1; word < (U(1)<<k); ) {
            ++tested;
            Row base;
            int cursor = 0;
            for (int j = 0; j < k; ++j) {
                bool bit = (word>>j)&1;
                append(base, cursor, bit ? b : a);
                cursor += bit ? 20 : 14;
            }
            std::fill(images.begin(), images.end(), -1);
            int applicable = 0;
            for (std::size_t j = 0; j < states.size(); ++j) {
                Row row = base;
                append(row, width, states[j]);
                int len = width+w;
                bool found = false;
                for (int t = 3; t <= ticks+12*radius; t += 3) {
                    len -= loss[last_six(row, len)];
                    if (len < w) break;
                    kernel(row);
                    if (t < ticks-12*radius || t%12) continue;
                    U value = row.bits[0] & mask;
                    auto it = std::find(states.begin(), states.end(), value);
                    if (it == states.end()) continue;
                    images[j*(2*radius+1) + (t-ticks)/12 + radius] = int(it-states.begin());
                    found = true;
                }
                applicable += found;
            }
            if (applicable >= 2) {
                if (comma) std::cout << ',';
                comma = true;
                std::cout << "[\"";
                for (int j = 0; j < k; ++j) std::cout << ((word>>j)&1 ? 'B' : 'A');
                std::cout << '"';
                for (int x : images) std::cout << ',' << x;
                std::cout << ']';
            }
            if (!word) break;
            U low = word & -word, next = word + low;
            word = next | (((next ^ word) >> 2) / low);
        }
    }
    std::cout << "],\"tested\":" << tested << "}\n";
} catch (const std::exception &e) {
    std::cerr << "wire_machine_fast: " << e.what() << '\n';
    return 1;
}
