// Find codewords which, when repeated, return after T ticks in the
// right-moving frame. Each bit lane represents one independent ring.
// wire.py checks the seams before accepting a pair of words.
#include "simd.hpp"
#include <algorithm>
#include <iostream>
#include <numeric>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using namespace simd;
using Words = std::vector<U>;

template <class V>
__attribute__((always_inline)) inline void enumerate(int n, int ticks, int rank, int threads,
                                                     Words &out) {
    constexpr int lanes = sizeof(V) / sizeof(U);
    constexpr int batch = 64 * lanes;
    std::vector<int> indices(n);
    std::iota(indices.begin(), indices.end(), 0);
    V bits[32]{}, valid;
    int low;
    initialize(bits, indices, low, valid);
    Cell<V> ring[34];
    for (U base = U(rank) * batch; base < U(1) << n; base += U(threads) * batch) {
        for (int i = low; i < n; ++i) bits[i] = V{} - ((base >> i) & U{1});
        for (int i = 0; i < n; ++i) ring[i].value = bits[i];
        // In moving coordinates a site sees itself and the next two
        // sites on its right. Duplicate the first two sites at the seam.
        for (int t = 0; t < ticks; ++t) {
            ring[n].value = ring[0].value;
            ring[n + 1].value = ring[1].value;
            int len = n + 2;
            shrink(ring, len);
        }
        V same = valid;
        for (int i = 0; i < n; ++i) same &= ~(bits[i] ^ ring[i].value);
        if (empty_mask(same)) continue;
        U mask[lanes];
        std::memcpy(mask, &same, sizeof(V));
        for (int j = 0; j < lanes; ++j)
            for (U m = mask[j]; m; m &= m - 1) out.push_back(base + j * 64 + __builtin_ctzll(m));
    }
}

void scalar(int n, int t, int rank, int threads, Words &out) { enumerate<U>(n, t, rank, threads, out); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(int n, int t, int rank, int threads, Words &out) {
    enumerate<V256>(n, t, rank, threads, out);
}
__attribute__((target("avx512f,popcnt"))) void avx512(int n, int t, int rank, int threads, Words &out) {
    enumerate<V512>(n, t, rank, threads, out);
}
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

int positive(const std::string &s) {
    size_t n;
    int x = std::stoi(s, &n);
    if (n != s.size() || x < 1) throw std::invalid_argument("expected positive integer");
    return x;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 5) throw std::invalid_argument("usage: wire_fast max_width ticks threads backend");
    const int width = positive(argv[1]), ticks = positive(argv[2]), threads = positive(argv[3]);
    if (width > 32) throw std::invalid_argument("maximum ring width is 32");
    std::string name = argv[4];
    auto kernel = select_backend(name, scalar, avx2, avx512);
    std::cout << "{\"backend\":\"" << name << "\",\"rings\":[";
    for (int n = 1; n <= width; ++n) {
        Words words;
#ifdef _OPENMP
#pragma omp parallel num_threads(threads)
        {
            Words local;
            kernel(n, ticks, omp_get_thread_num(), omp_get_num_threads(), local);
#pragma omp critical
            words.insert(words.end(), local.begin(), local.end());
        }
#else
        if (threads != 1) throw std::invalid_argument("recompile with -fopenmp for multiple threads");
        kernel(n, ticks, 0, 1, words);
#endif
        std::sort(words.begin(), words.end());
        if (n > 1) std::cout << ',';
        std::cout << '[';
        bool comma = false;
        for (U w : words) {
            if (comma) std::cout << ',';
            comma = true;
            std::cout << '"';
            for (int i = 0; i < n; ++i) std::cout << ((w >> i) & 1);
            std::cout << '"';
        }
        std::cout << ']';
    }
    std::cout << "]}\n";
} catch (const std::exception &e) {
    std::cerr << "wire_fast: " << e.what() << '\n';
    return 1;
}
