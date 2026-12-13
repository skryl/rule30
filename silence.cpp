// Can any of the 32 header patterns be reserved as an alarm?
// Evolve a single block repeated 1..6 times. Reuse the first observation
// with a different block to cover the word "1" as well as the zero words.
#include "simd.hpp"
#include <array>
#include <iostream>
#include <numeric>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using namespace simd;
constexpr int header = 5, trailer = 6, horizon = 384, repeats = 6;
constexpr int patterns = 1 << header;
constexpr int cells = header + 2 * horizon;
using Mask = std::uint32_t;
struct Missing {
    Mask once = 0, repeated = 0;
};

struct Plan {
    int b, l, r;
    std::vector<int> vars;
    std::array<std::array<int, cells>, repeats> cones;
    Plan(int width, int left, int right) : b(width), l(left), r(right) {
        if (b < 1 || b > 6 || l < 3 || l > 4 || r < 3 || r > 4)
            throw std::invalid_argument("need 1<=width<=6, 3<=left,right<=4");
        // In increasing bit order: block, trailer, header, left, right.
        // Both periods are indexed away from the initial patch.
        vars.resize(b + trailer + header + l + r);
        std::iota(vars.begin(), vars.end(), 0);
        for (int n = 1; n <= repeats; n++) {
            int end = header + n * b;
            for (int k = -horizon; k < header + horizon; ++k) {
                int &id = cones[n - 1][k + horizon];
                if (k < 0)
                    id = b + trailer + header + (-1 - k) % l;
                else if (k < header)
                    id = b + trailer + k;
                else if (k < end)
                    id = (k - header) % b;
                else if (k < end + trailer)
                    id = b + (k - end);
                else
                    id = b + trailer + header + l + (k - end - trailer) % r;
            }
        }
    }
    bool alternating(int i) const {
        int tail = (i >> (b + trailer + header)) & ((1 << l) - 1);
        return l == 4 && (tail == 5 || tail == 10);
    }
};

// Form the 32 mutually exclusive match masks by splitting on each bit.
// Site 0 is the least significant bit of a pattern. A lane is finished
// when every pattern has appeared at least once.
template <class V> __attribute__((always_inline)) inline bool complete(V *missing, const Cell<V> *row) {
    V eq[patterns];
    eq[0] = ~V{};
    for (int i = 0; i < header; ++i) {
        V v = row[i].value;
        for (int j = 0; j < (1 << i); ++j) {
            eq[j + (1 << i)] = eq[j] & v;
            eq[j] &= ~v;
        }
    }
    V any{};
    for (int j = 0; j < patterns; ++j) {
        missing[j] &= ~eq[j];
        any |= missing[j];
    }
    return empty_mask(any);
}

template <class V>
__attribute__((always_inline)) inline void save(const V *missing, Missing *at, Mask Missing::*field) {
    constexpr int lanes = sizeof(V) / sizeof(U);
    for (int j = 0; j < patterns; ++j) {
        if (empty_mask(missing[j])) continue;
        U masks[lanes];
        std::memcpy(masks, &missing[j], sizeof(V));
        for (int lane = 0; lane < lanes; ++lane) {
            for (U rem = masks[lane]; rem; rem &= rem - 1) {
                int k = lane * 64 + __builtin_ctzll(rem);
                at[k].*field |= Mask{1} << j;
            }
        }
    }
}

using Observations = std::vector<Missing>;
template <class V>
__attribute__((always_inline)) inline void enumerate(const Plan &p, int rank, int threads,
                                                     Observations &obs) {
    constexpr int batch = 8 * sizeof(V);
    V bits[6 + trailer + header + 8]{}, valid;
    int low;
    initialize(bits, p.vars, low, valid);
    std::vector<Cell<V>> row(cells);
    // The left and right periods are constant across a batch.
    for (U base = U(rank) * batch; base < obs.size(); base += U(threads) * batch) {
        if (p.alternating(base)) continue;
        for (size_t i = low; i < p.vars.size(); ++i) bits[i] = V{} - ((base >> i) & U{1});
        V missing[patterns];
        for (auto &m : missing) m = valid;
        bool done = false;
        for (int j = 0; j < repeats; ++j) {
            for (int i = 0; i < cells; ++i) row[i].value = bits[p.cones[j][i]];
            int width = cells;
            for (int pad = horizon; pad >= 0; --pad) {
                if (complete(missing, row.data() + pad)) {
                    done = true;
                    break;
                }
                if (pad) shrink(row.data(), width);
            }
            if (done) break;
            if (!j) save(missing, &obs[base], &Missing::once);
        }
        if (!done) save(missing, &obs[base], &Missing::repeated);
    }
}

void scalar(const Plan &p, int rank, int threads, Observations &r) { enumerate<U>(p, rank, threads, r); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) void avx2(const Plan &p, int rank, int threads, Observations &r) {
    enumerate<V256>(p, rank, threads, r);
}
__attribute__((target("avx512f,popcnt"))) void avx512(const Plan &p, int rank, int threads,
                                                      Observations &r) {
    enumerate<V512>(p, rank, threads, r);
}
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

int positive(const std::string &s) {
    size_t n;
    int x = std::stoi(s, &n);
    if (n != s.size() || x <= 0) throw std::invalid_argument("expected positive integer");
    return x;
}

void report(const Plan &p, const Observations &obs, const std::string &backend) {
    U single = 0, zeros = 0, remaining = 0;
    int blocks = 1 << p.b;
    U tested =
        (U{1} << (header + trailer + p.r)) * ((1 << p.l) - (p.l == 4 ? 2 : 0)) * blocks * (blocks - 1);
    std::cout << "{\"backend\":\"" << backend << "\",\"horizon\":" << horizon << ",\"tested\":" << tested
              << ",\"residuals\":[";
    for (int i = 0; i < int(obs.size()); ++i) {
        if (obs[i].once) ++single;
        if (!obs[i].repeated) continue;
        ++zeros;
        int z = i % blocks;
        for (int o = 0; o < blocks; ++o) {
            if (o == z) continue;
            Mask absent = obs[i].repeated & obs[i - z + o].once;
            if (!absent) continue;
            if (remaining++) std::cout << ',';
            std::cout << '[' << i << ',' << o << ',' << absent << ']';
        }
    }
    std::cout << "],\"after_zero\":" << single << ",\"after_zeros\":" << zeros << "}\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 6) throw std::invalid_argument("usage: silence width left right threads backend");
    Plan p(positive(argv[1]), positive(argv[2]), positive(argv[3]));
    const int threads = positive(argv[4]);
    std::string backend = argv[5];
    auto runner = select_backend(backend, scalar, avx2, avx512);
    Observations obs(U{1} << p.vars.size());
#ifdef _OPENMP
#pragma omp parallel num_threads(threads)
    {
        runner(p, omp_get_thread_num(), omp_get_num_threads(), obs);
    }
#else
    if (threads != 1) throw std::invalid_argument("compile with -fopenmp for multiple threads");
    runner(p, 0, 1, obs);
#endif
    report(p, obs, backend);
} catch (const std::exception &e) {
    std::cerr << "silence: " << e.what() << '\n';
    return 1;
}
