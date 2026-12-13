// Exact search for the six shortest silent inputs of the pass pilot.
// One integer stores a *temporal* trace in the right-moving frame. The
// nearest cell is bit zero of an exterior. Blocks are low bit first in
// increasing site order. See Rule30/Plan/Boundary.lean for the reduction.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using U = std::uint32_t;
using Count = std::uint64_t;
using Total = unsigned __int128;

constexpr U mask(int n) { return U((Count{1} << n) - 1); }

struct Trace {
    U a, d; // first cell, OR of first and second
    Trace prefix(int n) const { return {a & mask((n + 1) / 2), d & mask(n / 2)}; }
    bool operator<(Trace y) const { return a == y.a ? d < y.d : a < y.a; }
    // Column to the left starts at bit v and toggles when d is set.
    Trace push(U v) const {
        U z = (d << 1) | v;
        z ^= z << 1;
        z ^= z << 2;
        z ^= z << 4;
        z ^= z << 8;
        z ^= z << 16;
        return {z, z | a};
    }
    Trace block(U bits, int b) const {
        Trace x = *this;
        while (b) x = x.push((bits >> --b) & 1);
        return x;
    }
};

struct Boundary {
    Trace trace{};
    U example = 0;
    Count weight = 0;
};

// Traces are truncated after *each* prepend. Store one concrete suffix
// and the exact number of tails represented by a key.
using Table = std::map<Trace, Boundary>;
Table build(int size) {
    Table current;
    current[{0, 0}].weight = 1;
    for (int n = 1; n <= size; ++n) {
        Table next;
        for (auto &[s, v] : current) {
            for (U b : {0u, 1u}) {
                Trace k = s.push(b).prefix(n);
                Boundary &dest = next[k];
                dest.trace = k;
                if (!dest.weight) dest.example = (v.example << 1) | b;
                dest.weight += v.weight;
            }
        }
        current.swap(next);
    }
    return current;
}

struct Group {
    Boundary first;
    std::vector<Boundary> full;
};

std::vector<Group> group(int short_size, int full_size) {
    Table small = build(short_size);
    std::map<Trace, Group> groups;
    for (auto &[k, v] : small) groups[k].first = v;
    for (auto &[k, v] : build(full_size)) groups.at(k.prefix(short_size)).full.push_back(v);
    std::vector<Group> result;
    Count total = 0;
    for (auto &[k, g] : groups) {
        Count sum = 0;
        for (auto v : g.full) sum += v.weight;
        if (sum != (g.first.weight << (full_size - short_size)))
            throw std::logic_error("boundary multiplicity mismatch");
        total += sum;
        result.push_back(std::move(g));
    }
    if (total != (Count{1} << full_size)) throw std::logic_error("incomplete tail cover");
    return result;
}

enum Label { Zero, One, End, Gap };
struct Dictionary {
    U words[4]{};
    template <bool exact> bool add(int label, U value) {
        U flag = U{1} << value;
        if (words[label] & flag) return true;
        if (exact && words[label]) return false;
        if ((words[0] | words[1] | words[2] | words[3]) & flag) return false;
        words[label] |= flag;
        return true;
    }
};

// Rightmost block first. Column order is 0,1 and 00,01,10,11 respectively.
constexpr int goal1[3][2] = {{End, End}, {Gap, Zero}, {Gap, One}};
constexpr int goal2[5][4] = {{End, End, End, End},
                             {Gap, One, Gap, One},
                             {Gap, Zero, Gap, Zero},
                             {Gap, Gap, Zero, Zero},
                             {Gap, Gap, One, One}};

struct Code {
    U z, o, e, left, right;
};

struct Result {
    Total first = 0, full = 0;
    Count partial = 0, combined = 0;
    Code witness{};
};

struct Search {
    // For n=1,2, output width is (2n+1)b while time is larger by nq.
    // Thus nq left bits nearest the first slot are beyond the observed
    // window in moving coordinates. Remaining left bits are read in order.
    int b, q, t1, t2;
    explicit Search(int width, int extra) : b(width), q(extra), t1(3 * b + q), t2(5 * b + 2 * q) {}

    // A known left bit contributes XOR with the predecessor trace. In
    // exact mode force each fresh left bit by one prescribed output bit.
    // In flexible mode branch over just the unknown part of this block.
    template <int N, bool exact, class Accept>
    bool extend(std::array<Trace, N> x, Dictionary dict, U left, int j, Accept &accept) const {
        constexpr int slots = N == 2 ? 3 : 5;
        constexpr int force = N == 2 ? 1 : 0;
        if (j == slots) {
            return accept(left, dict);
        }
        const int *labels = N == 2 ? goal1[j] : goal2[j];
        const int t = N == 2 ? t1 : t2;
        const int pos = (N / 2) * q + j * b;
        const int fixed = N == 2 ? 0 : std::clamp(t1 - pos, 0, b);
        // force only refers to zero, one or end before gap is first seen.
        U forced = 0;
        if (exact) {
            U known = dict.words[labels[force]];
            if (!known) throw std::logic_error("missing exact block");
            forced = __builtin_ctz(known);
        }
        for (U choice = 0; choice < (U{1} << (exact ? 0 : b - fixed)); ++choice) {
            U l = left | (choice << (pos + fixed));
            auto next = x;
            Dictionary updated = dict;
            bool ok = true;
            for (int k = 0; k < N; ++k) {
                int a = (k + force) % N;
                U value = 0;
                Trace current = x[a];
                for (int i = 0; i < b; ++i) {
                    U bit = (l >> (pos + i)) & 1;
                    Trace child = current.push(bit);
                    if (exact && k == 0 && i >= fixed) {
                        U need = (forced >> (b - 1 - i)) & 1;
                        U flip = need ^ ((child.a >> t) & 1);
                        l |= flip << (pos + i);
                        child.a ^= U{0} - flip;
                        child.d = child.a | current.a;
                    }
                    value = 2 * value + ((child.a >> t) & 1);
                    current = child;
                }
                if (!updated.add<exact>(labels[a], value)) {
                    ok = false;
                    break;
                }
                next[a] = current;
            }
            if (ok && extend<N, exact>(next, updated, l, j + 1, accept)) return true;
        }
        return false;
    }

    template <bool exact> Result run(const Group &g, bool first) const {
        Result result;
        const U limit = U{1} << b;
        for (U e = 0; e < limit; ++e) {
            Trace tail = g.first.trace.block(e, b);
            for (U z = 0; z < limit; ++z)
                for (U o = 0; o < limit; ++o) {
                    if (e == z || e == o || z == o) continue;
                    Dictionary initial{{U{1} << z, U{1} << o, U{1} << e, 0}};
                    auto second = [&](U prefix, Dictionary dict) {
                        result.first += g.first.weight;
                        ++result.partial;
                        result.combined += g.full.size();
                        for (const auto &v : g.full) {
                            Trace end = v.trace.block(e, b);
                            Trace a = end.block(z, b), d = end.block(o, b);
                            std::array<Trace, 4> states{a.block(z, b), d.block(z, b), a.block(o, b),
                                                        d.block(o, b)};
                            for (int k = 0; k < 2 * q; ++k)
                                for (auto &s : states) s = s.push((prefix >> k) & 1);
                            auto hit = [&](U left, Dictionary) {
                                if (!result.full) result.witness = {z, o, e, left, v.example};
                                result.full += v.weight;
                                return first;
                            };
                            if (extend<4, exact>(states, dict, prefix, 0, hit)) return true;
                        }
                        return false;
                    };
                    for (U p = 0; p < (U{1} << q); ++p) {
                        std::array<Trace, 2> states{tail.block(z, b), tail.block(o, b)};
                        for (int k = 0; k < q; ++k)
                            for (auto &s : states) s = s.push((p >> k) & 1);
                        if (extend<2, exact>(states, initial, p, 0, second)) return result;
                    }
                }
        }
        return result;
    }
};

std::string decimal(Total n) {
    if (!n) return "0";
    std::string s;
    while (n) {
        s += char('0' + n % 10);
        n /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

std::string bits(U n, int b) {
    std::string s;
    while (b--) {
        s += char('0' + (n & 1));
        n >>= 1;
    }
    return s;
}

int number(const std::string &s) {
    size_t end;
    int n = std::stoi(s, &end);
    if (end != s.size()) throw std::invalid_argument("expected integer");
    return n;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 5 && !(argc == 6 && std::string(argv[5]) == "--first"))
        throw std::invalid_argument("expected width tau exact|lookup threads [--first]");
    const bool first = argc == 6;
    const int b = number(argv[1]), tau = number(argv[2]), threads = number(argv[4]);
    const std::string mode = argv[3];
    if (b < 2 || b > 4 || tau < 2 * b || tau > 2 * b + 2 || threads <= 0 ||
        (mode != "exact" && mode != "lookup"))
        throw std::invalid_argument("use 2<=width<=4, 2b<=tau<=2b+2, exact|lookup, threads>=1");
    Search p(b, tau - 2 * b);
    auto start = std::chrono::steady_clock::now();
    auto groups = group(p.t1 + b, p.t2 + 2 * b);
    std::vector<Result> totals(groups.size());
    // In witness mode stop at the first match in key order.
    if (first) {
        for (size_t i = 0; i < groups.size(); ++i) {
            totals[i] = mode == "exact" ? p.run<true>(groups[i], true) : p.run<false>(groups[i], true);
            if (totals[i].full) break;
        }
    } else {
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) num_threads(threads)
#else
        if (threads != 1) throw std::invalid_argument("compile with -fopenmp for multiple threads");
#endif
        for (int i = 0; i < int(groups.size()); ++i)
            totals[i] = mode == "exact" ? p.run<true>(groups[i], false) : p.run<false>(groups[i], false);
    }
    Result r;
    size_t keys = 0;
    for (size_t i = 0; i < totals.size(); ++i) {
        auto &v = totals[i];
        keys += groups[i].full.size();
        if (v.full && !r.full) r.witness = v.witness;
        r.first += v.first;
        r.full += v.full;
        r.partial += v.partial;
        r.combined += v.combined;
    }
    auto duration = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << "{\"width\":" << b << ",\"tau\":" << tau << ",\"mode\":\"" << mode
              << "\",\"right_bits\":[" << p.t1 + b << ',' << p.t2 + 2 * b << "],\"classes\":["
              << groups.size() << ',' << keys << "],\"status\":\"" << (r.full ? "sat" : "unsat")
              << "\",\"nominal\":" << decimal(Total{1} << (5 * b + 2 * p.t2));
    if (!first || !r.full)
        std::cout << ",\"one_bit_matches\":" << decimal(r.first) << ",\"one_bit_classes\":" << r.partial
                  << ",\"extensions\":" << r.combined << ",\"matches\":" << decimal(r.full);
    std::cout << ",\"seconds\":" << duration << ",\"layout\":";
    if (!r.full)
        std::cout << "null";
    else {
        const Code &v = r.witness;
        std::string header = bits(v.left, p.t2);
        std::reverse(header.begin(), header.end());
        std::cout << "{\"zero\":\"" << bits(v.z, b) << "\",\"one\":\"" << bits(v.o, b) << "\",\"end\":\""
                  << bits(v.e, b) << "\",\"header\":\"" << header << "\",\"left\":\"0\",\"right\":\""
                  << bits(v.right, p.t2 + 2 * b) << "\"}";
    }
    std::cout << "}\n";
} catch (const std::exception &e) {
    std::cerr << "exterior: " << e.what() << '\n';
    return 1;
}
