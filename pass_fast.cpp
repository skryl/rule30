// Necessary condition for a padded pass. Input lines from pass_search.py
// are "initial-word elapsed-ticks expected-slots", in increasing site order.
// Decode a b-bit slot with the same number of extra cells on either side.
// The same disjoint sets of windows must work at initialization and later.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <iostream>
#include <numeric>
#include <sstream>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using namespace simd;

struct Trial {
    int ticks;
    std::vector<unsigned char> cells, labels;
};

struct Plan {
    int b, h, left, right, window, max_cells = 0;
    // Flattened lists of the distinct initial windows, one per symbol.
    std::array<std::vector<int>,4> initial;
    std::vector<int> variables;
    std::array<int,4> capacity{};
    std::vector<Trial> trials;

    Plan(int b, int h, int l, int r, int context) : b(b), h(h), left(l), right(r) {
        if (b < 2 || h < 1 || l < 1 || r < 1 || 3LL*b + h + l + r > 63 || context > b)
            throw std::invalid_argument("invalid widths, context larger than block or more than 63 input bits");
        variables.resize(3*b+h+l+r);
        std::iota(variables.begin(), variables.end(), 0);
        // Vary the initial prefix fastest. Many batches fail together.
        std::rotate(variables.begin(), variables.begin()+3*b, variables.end());
        window = b + 2*context;
        // Every possible input context occurs on a word of length at most
        // three. Each side can include at most one neighboring block.
        for (int n = 1; n <= 3; ++n) {
            for (int v = 0; v < (1 << n); ++v) {
                std::string word(n, '0');
                for (int j = 0; j < n; ++j) word[j] += (v >> j) & 1;
                for (int j = 0; j <= n; ++j) {
                    int a = j == n ? 2 : word[j]-'0';
                    std::vector<int> ids;
                    for (int k = -context; k < b+context; ++k)
                        ids.push_back(source(word, j*b+k));
                    auto &prior = initial[a];
                    bool found = false;
                    for (auto it = prior.begin(); it != prior.end(); it += window)
                        if (std::equal(ids.begin(), ids.end(), it)) found = true;
                    if (!found) prior.insert(prior.end(), ids.begin(), ids.end());
                }
            }
        }
        for (int a = 0; a < 4; ++a) capacity[a] = int(initial[a].size());
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream input(line);
            std::string word, output, extra;
            int t;
            if (!(input >> word >> t >> output) || input >> extra || t < 0 ||
                word.find_first_not_of("01") != std::string::npos ||
                output.find_first_not_of("01$.") != std::string::npos ||
                word.size() > size_t(INT_MAX/b-1) || output.size() > size_t(INT_MAX/b) ||
                2LL*t + 2*context + b*static_cast<long long>(output.size()) > INT_MAX)
                throw std::invalid_argument("bad trial or cone too large");
            Trial tr{t, {}, {}};
            for (char c : output) {
                int symbol = int(std::string("01$.").find(c));
                if (capacity[symbol] > INT_MAX-window) throw std::invalid_argument("too many samples");
                capacity[symbol] += window;
                tr.labels.push_back(symbol);
            }
            // Coordinates relative to the first slot. The header is [-h,0).
            for (int i = -t-context; i < int(output.size())*b + t + context; ++i)
                tr.cells.push_back(source(word,i));
            max_cells = std::max(max_cells, int(tr.cells.size()));
            trials.push_back(std::move(tr));
        }
        if (trials.empty()) throw std::invalid_argument("no trials");
    }

    int source(const std::string &word, int i) const {
        if (i < -h) return 3*b + h + (-h-1-i)%left;
        if (i < 0) return 3*b + h+i;
        int slot = i/b, n = int(word.size());
        if (slot < n) return (word[slot]-'0')*b + i%b;
        if (slot == n) return 2*b + i%b;
        return 3*b + h + left + (i-(n+1)*b)%right;
    }

    void print(U id) const {
        if (id == none) { std::cout << "null"; return; }
        std::string bits(variables.size(), '0');
        for (size_t i = 0; i < bits.size(); ++i) bits[variables[i]] += (id >> i) & 1;
        std::cout << "{\"zero\":\"" << bits.substr(0,b) << "\",\"one\":\"" << bits.substr(b,b)
                  << "\",\"end\":\"" << bits.substr(2*b,b) << "\",\"header\":\"" << bits.substr(3*b,h)
                  << "\",\"left\":\"" << bits.substr(3*b+h,left) << "\",\"right\":\""
                  << bits.substr(3*b+h+left,right) << "\"}";
    }
};

struct Count { U total = 0, first = none; };
using Results = std::vector<Count>;

template<class V>
__attribute__((always_inline)) inline void enumerate(
        const Plan &p, int rank, int threads, Results &results) {
    constexpr int lanes = sizeof(V)/sizeof(U), batch = 64*lanes;
    const int n = int(p.variables.size()), b = p.b, window = p.window;
    const U count = U(1) << n;
    alignas(64) V bits[64]{};
    int low;
    V valid;
    initialize(bits, p.variables, low, valid);
    std::vector<Cell<V>> row(p.max_cells);
    std::array<std::vector<Cell<V>>,4> seen;
    for (int a = 0; a < 4; ++a) seen[a].resize(p.capacity[a]);

    for (U base = U(rank)*batch; base < count; base += U(threads)*batch) {
        for (int i = low; i < n; ++i)
            bits[p.variables[i]] = V{} - ((base >> i) & U(1));
        V live = valid;
        // The canonical initial slots must decode to 0, 1 and end.
        std::array<int,4> used{};
        for (int a = 0; a < 3; ++a) {
            for (int k : p.initial[a]) seen[a][used[a]++].value = bits[k];
            for (int c = 0; c < a; ++c) {
                V diff{};
                for (int k = 0; k < b; ++k) diff |= bits[a*b+k] ^ bits[c*b+k];
                live &= diff;
            }
        }
        if (empty_mask(live)) continue;
        for (size_t j = 0; j < p.trials.size(); ++j) {
            const Trial &tr = p.trials[j];
            int width = int(tr.cells.size());
            for (int i = 0; i < width; ++i) row[i].value = bits[tr.cells[i]];
            for (int t = 0; t < tr.ticks; ++t) shrink(row.data(), width);
            // A single dictionary must work across all words and checkpoints.
            // A new sample may equal previous samples of its own symbol only.
            int pos = 0;
            for (int a : tr.labels) {
                for (int c = 0; c < 4; ++c) {
                    if (c == a) continue;
                    for (int start = 0; start < used[c]; start += window) {
                        V diff{};
                        for (int k = 0; k < window; ++k)
                            diff |= seen[c][start+k].value ^ row[pos+k].value;
                        live &= diff;
                    }
                }
                if (empty_mask(live)) break;
                for (int k = 0; k < window; ++k) seen[a][used[a]++] = row[pos+k];
                pos += b;
            }
            if (empty_mask(live)) break;
            U masks[lanes];
            std::memcpy(masks, &live, sizeof(V));
            Count &result = results[j];
            for (int lane = 0; lane < lanes; ++lane) {
                if (!masks[lane]) continue;
                result.total += __builtin_popcountll(masks[lane]);
                if (result.first == none)
                    result.first = base + 64*lane + __builtin_ctzll(masks[lane]);
            }
        }
    }
}

void scalar(const Plan &p, int rank, int threads, Results &r) { enumerate<U>(p, rank, threads, r); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
void avx2(const Plan &p, int rank, int threads, Results &r) { enumerate<V256>(p, rank, threads, r); }
__attribute__((target("avx512f,popcnt")))
void avx512(const Plan &p, int rank, int threads, Results &r) { enumerate<V512>(p, rank, threads, r); }
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif

int number(const std::string &arg, int minimum = 1) {
    size_t n;
    int x = std::stoi(arg, &n);
    if (n != arg.size() || x < minimum) throw std::invalid_argument("invalid numeric argument");
    return x;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 7 && argc != 8)
        throw std::invalid_argument("usage: pass_fast width header left right threads backend [context]");
    std::string backend = argv[6];
    auto runner = select_backend(backend, scalar, avx2, avx512);
    const int threads = number(argv[5]);
    Plan p(number(argv[1]), number(argv[2]), number(argv[3]), number(argv[4]),
           argc == 8 ? number(argv[7], 0) : 0);
    Results results(p.trials.size());
    auto start = std::chrono::steady_clock::now();
#ifdef _OPENMP
    #pragma omp parallel num_threads(threads)
    {
        Results local(p.trials.size());
        runner(p, omp_get_thread_num(), omp_get_num_threads(), local);
        #pragma omp critical
        {
            for (size_t j = 0; j < results.size(); ++j) {
                results[j].total += local[j].total;
                results[j].first = std::min(results[j].first, local[j].first);
            }
        }
    }
#else
    if (threads != 1) throw std::invalid_argument("recompile with -fopenmp for multiple threads");
    runner(p, 0, 1, results);
#endif
    auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "{\"tested\":" << (U(1) << p.variables.size())
              << ",\"seconds\":" << seconds << ",\"backend\":\"" << backend << "\",\"prefixes\":[";
    bool comma = false;
    for (const auto &r : results) {
        if (comma) std::cout << ',';
        std::cout << "{\"matches\":" << r.total << ",\"code\":";
        p.print(r.first);
        std::cout << '}';
        comma = true;
    }
    std::cout << "]}\n";
} catch (const std::exception &e) {
    std::cerr << "pass_fast: " << e.what() << '\n';
    return 1;
}
