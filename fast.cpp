// Exact enumeration of the bounded Code search in search.py.
// Build: g++ -O3 -std=c++17 -fopenmp fast.cpp -o fast
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define X86_DISPATCH 1
#endif

namespace {
using U = std::uint64_t;
constexpr U none = std::numeric_limits<U>::max();
enum Goal : signed char { active = -2, halt = -1, zero = 0, one = 1 };

struct Options {
    int width = 4, period = 3, stride = 4, detector = 3, bound = 2, steps = 2, threads = 1;
    std::string rules = "11,", backend = "auto";
};

Options parse(int argc, char **argv) {
    Options o;
    for (int i = 1; i < argc; i += 2) {
        std::string flag = argv[i];
        if (i + 1 >= argc) throw std::invalid_argument("missing value for " + flag);
        std::string arg = argv[i+1];
        if (flag == "--backend") { o.backend = arg; continue; }
        if (flag == "--rules") { o.rules = arg; continue; }
        size_t end = 0;
        int n = std::stoi(arg, &end);
        if (end != arg.size()) throw std::invalid_argument("expected integer for " + flag);
        if (flag == "--width") o.width = n;
        else if (flag == "--period") o.period = n;
        else if (flag == "--stride") o.stride = n;
        else if (flag == "--detector") o.detector = n;
        else if (flag == "--bound") o.bound = n;
        else if (flag == "--steps") o.steps = n;
        else if (flag == "--threads") o.threads = n;
        else throw std::invalid_argument("unknown option " + flag);
    }
    if (o.width < 2 || o.period < 1 || o.stride < 1 || o.detector < 1 ||
        o.bound < 0 || o.steps < 0 || o.threads < 1)
        throw std::invalid_argument("invalid bounds");
    if (3LL*o.width + 2LL*o.period > 63 || o.bound >= 63 ||
        2LL*o.stride*o.steps + o.detector > std::numeric_limits<int>::max())
        throw std::invalid_argument("candidate count, word index or cone exceeds integer range");
    if (o.rules.find_first_not_of("01,") != std::string::npos)
        throw std::invalid_argument("rules must be comma-separated binary words");
#ifndef _OPENMP
    if (o.threads != 1) throw std::invalid_argument("recompile with -fopenmp for multiple threads");
#endif
    return o;
}

struct Trial {
    // Initial light cone in increasing site order, represented by indices into
    // zero ++ one ++ end ++ left ++ right. Goals cover every tick until halt or limit.
    std::vector<unsigned char> cells;
    std::vector<Goal> goals;
};

struct Plan {
    int w, p, d, variables, max_cells = 0;
    std::vector<int> marker, free_bits;
    std::vector<Trial> trials;
    U multiplicity = 1;

    explicit Plan(const Options &o) : w(o.width), p(o.period), d(o.detector), variables(3*w+2*p) {
        std::vector<std::string> rules(1);
        for (char c : o.rules) {
            if (c == ',') rules.emplace_back();
            else rules.back() += c;
        }
        // The empty word forces the unique detector, even when it extends into the tail.
        for (int i = 1-d; i <= 0; ++i) marker.push_back(source("", i));

        for (int n = 1; n <= o.bound; ++n) {
            for (U bits = 0; bits < (U(1)<<n); ++bits) {
                std::string word(n, '0');
                for (int k = 0; k < n; ++k) word[k] += (bits >> (n-1-k)) & 1;
                Trial tr;
                std::string tape = word;
                for (int j = 0; ; ++j) {
                    tr.goals.resize(j*o.stride+1, active);
                    tr.goals.back() = tape.empty() ? halt : tape.front() == '1' ? one : zero;
                    if (tape.empty() || j == o.steps) break;
                    if (tape.front() == '1') tape += rules[j % rules.size()];
                    tape.erase(0, 1);
                }
                int h = int(tr.goals.size()) - 1;
                max_cells = std::max(max_cells, 2*h+d);
                for (int i = 1-d-h; i <= h; ++i) tr.cells.push_back(source(word, i));
                trials.push_back(std::move(tr));
            }
        }

        // The two one-letter inputs force their t=0 head bits. Tail bits that
        // occur nowhere can be counted by multiplicity. Keep every block bit
        // because the three blocks must be pairwise distinct.
        std::array<bool, 64> used{};
        for (int i : marker) used[i] = true;
        for (const auto &tr : trials) for (int i : tr.cells) used[i] = true;
        // Vary bits of 'one' fastest, batching candidates that often fail
        // together on the first trial ('0').
        for (int first : {w, 0, 2*w, 3*w, 3*w+p}) {
            int len = first < 3*w ? w : p;
            for (int k = 0; k < len; ++k) {
                int i = first+k;
                if (!trials.empty() && (i == 0 || i == w)) continue;
                if (i >= 3*w && !used[i]) multiplicity *= 2;
                else free_bits.push_back(i);
            }
        }
    }
    int source(const std::string &word, int i) const {
        if (i > 0) return 3*w + p + (i-1)%p;
        int j = -i / w, k = -i % w;
        if (j < int(word.size())) return (word[j]-'0')*w + k;
        if (j == int(word.size())) return 2*w+k;
        return 3*w + (-i-(int(word.size())+1)*w)%p;
    }
    void print_code(U id) const {
        if (id == none) { std::cout << "null"; return; }
        std::string bits(variables, '0');
        if (!trials.empty()) bits[w] = '1';
        for (size_t i = 0; i < free_bits.size(); ++i) bits[free_bits[i]] += (id >> i) & 1;
        std::string pattern;
        for (int i : marker) pattern += bits[i];
        std::cout << "{\"zero\":\"" << bits.substr(0,w) << "\",\"one\":\"" << bits.substr(w,w)
                  << "\",\"end\":\"" << bits.substr(2*w,w) << "\",\"left\":\"" << bits.substr(3*w,p)
                  << "\",\"right\":\"" << bits.substr(3*w+p,p) << "\",\"halt\":\"" << pattern << "\"}";
    }
};

struct Result {
    U matches = 0, witness = none;
};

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

// Each bit of V carries one independent candidate. Vector operations happen
// only in the target-specific wrappers below, so the binary is safe on CPUs
// without AVX. The scalar path performs the same operations on 64 candidates.
template<class V>
__attribute__((always_inline)) inline void enumerate(const Plan &plan, int rank, int threads,
                                                    Result &result) {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    const int n = int(plan.free_bits.size());
    const U count = U(1) << n;
    const int w = plan.w, d = plan.d;
    alignas(64) V bits[64]{};
    if (!plan.trials.empty()) bits[w] = ~V{};
    // Low-order bits of candidate indices repeat unchanged in every batch.
    int low = 0;
    for (; low < n && (1 << low) < batch; ++low) {
        U pattern[lanes]{};
        for (int k = 0; k < batch; ++k)
            pattern[k/64] |= U((k >> low) & 1) << (k%64);
        std::memcpy(&bits[plan.free_bits[low]], pattern, sizeof(V));
    }
    V valid = ~V{};
    if (count < batch) {
        U mask[lanes]{};
        for (U k = 0; k < count; ++k) mask[k/64] |= U(1) << (k%64);
        std::memcpy(&valid, mask, sizeof(V));
    }
    struct alignas(sizeof(V)) Cell { V value; };
    std::vector<Cell> row(plan.max_cells);
    for (U base = U(rank)*batch; base < count; base += U(threads)*batch) {
        for (int i = low; i < n; ++i)
            bits[plan.free_bits[i]] = V{} - ((base >> i) & U(1));

        V ze{}, oe{}, zo{};
        for (int k = 0; k < w; ++k) {
            ze |= bits[k] ^ bits[2*w+k];
            oe |= bits[w+k] ^ bits[2*w+k];
            zo |= bits[k] ^ bits[w+k];
        }
        V live = valid & ze & oe & zo;
        if (empty_mask(live)) continue;

        for (const auto &tr : plan.trials) {
            int width = int(tr.cells.size());
            for (int i = 0; i < width; ++i) row[i].value = bits[tr.cells[i]];
            for (Goal g : tr.goals) {
                int pad = (width-d)/2;
                V different{};
                for (int i = 0; i < d; ++i)
                    different |= row[pad+i].value ^ bits[plan.marker[i]];
                live &= (g == halt ? ~different : different);
                if (g == zero) live &= ~row[pad+d-1].value;
                if (g == one) live &= row[pad+d-1].value;
                if (width == d || (g != active && empty_mask(live))) break;
                // Trim one cell from each edge. Writing left to right leaves
                // all three inputs of the next update available in place.
                width -= 2;
                for (int i = 0; i < width; ++i)
                    row[i].value ^= row[i+1].value | row[i+2].value;
            }
            if (empty_mask(live)) break;
        }
        U matches[lanes];
        std::memcpy(matches, &live, sizeof(V));
        for (int i = 0; i < lanes; ++i) {
            U mask = matches[i];
            if (mask) {
                result.matches += __builtin_popcountll(mask);
                if (result.witness == none) result.witness = base + 64*i + __builtin_ctzll(mask);
            }
        }
    }
}

using Runner = void (*)(const Plan &, int, int, Result &);
void scalar(const Plan &p, int rank, int threads, Result &r) { enumerate<U>(p, rank, threads, r); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
void avx2(const Plan &p, int rank, int threads, Result &r) { enumerate<V256>(p, rank, threads, r); }
__attribute__((target("avx512f,popcnt")))
void avx512(const Plan &p, int rank, int threads, Result &r) { enumerate<V512>(p, rank, threads, r); }
#endif

Runner select_backend(std::string &name) {
#ifdef X86_DISPATCH
    if ((name == "auto" || name == "avx512") &&
        __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("popcnt")) {
        name = "avx512"; return avx512;
    }
    if ((name == "auto" || name == "avx2") &&
        __builtin_cpu_supports("avx2") && __builtin_cpu_supports("popcnt")) {
        name = "avx2"; return avx2;
    }
#endif
    if (name == "auto" || name == "scalar") { name = "scalar"; return scalar; }
    throw std::invalid_argument("unknown or unsupported backend: " + name);
}
} // namespace

int main(int argc, char **argv) try {
    Options o = parse(argc, argv);
    auto runner = select_backend(o.backend);
    auto start = std::chrono::steady_clock::now();
    Plan plan(o);
    Result total;
#ifdef _OPENMP
    #pragma omp parallel num_threads(o.threads)
    {
        Result local;
        runner(plan, omp_get_thread_num(), omp_get_num_threads(), local);
        #pragma omp critical
        {
            total.matches += local.matches;
            total.witness = std::min(total.witness, local.witness);
        }
    }
#else
    runner(plan, 0, 1, total);
#endif
    auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << "{\"tested\":" << (U(1) << plan.variables)
              << ",\"matches\":" << total.matches*plan.multiplicity
              << ",\"code\":";
    plan.print_code(total.witness);
    std::cout << ",\"seconds\":" << seconds << ",\"backend\":\"" << o.backend << "\"}\n";
} catch (const std::exception &e) {
    std::cerr << "fast: " << e.what() << '\n';
    return 1;
}
