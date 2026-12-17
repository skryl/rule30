// Enumerate all indefinitely extendible 68-tick traces under the 34-tick pair.
// Build with g++ -O3 -std=c++17 continuations.cpp -o continuations.
// Default representation (a, a OR b). --literal stores both raw columns.
// The output graph is small. The intermediate search takes several GiB.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = __uint128_t;
using Small = std::uint64_t;
using Index = std::uint32_t;
constexpr unsigned width = 68;
constexpr Word mask = (Word(1) << width) - 1;
constexpr Index absent = UINT32_MAX;
constexpr Index buckets = Index(1) << 27;
constexpr Index limit = buckets * 3 / 4;

Word rotate(Word x, unsigned d) {
    return (x >> d) | ((x << (width - d)) & mask);
}

// The zero-starting antiderivative. Bit t+1 is the XOR through time t.
Word integral(Word word) {
    for (unsigned i = 1; i < width; i *= 2) word ^= word << i;
    return (word << 1) & mask;
}

bool odd(Word x) {
    return __builtin_parityll(Small(x) ^ Small(x >> 64));
}

struct Trace {
    Word a, b;
    bool doubled;

    // Symmetry is simultaneous time translation of both columns.
    // For a nonzero nearest ray, its least integer rotation has low bit 1.
    void normalize() {
        Word choices = a ? a : b;
        Word x = a, y = b;
        while (choices) {
            unsigned r = Small(choices) ? __builtin_ctzll(Small(choices)) :
                64 + __builtin_ctzll(Small(choices >> 64));
            choices &= choices - 1;
            Word next = rotate(a, r);
            if (next < x || (next == x && rotate(b, r) < y)) {
                x = next;
                y = rotate(b, r);
            }
        }
        a = x;
        b = y;
    }
};

struct Vertex {
    Small lowA, lowB;
    std::array<Index, 2> edges = {absent, absent};
    std::uint16_t high;

    explicit Vertex(Trace t) : lowA(t.a), lowB(t.b),
        high((t.a >> 64) | ((t.b >> 64) << 4) | (t.doubled << 8)) {}

    Trace trace() const {
        return {lowA | (Word(high & 15) << 64),
                lowB | (Word((high >> 4) & 15) << 64),
                bool(high & 256)};
    }

    bool matches(const Vertex& v) const {
        return lowA == v.lowA && lowB == v.lowB && high == v.high;
    }
};

// Hashes find candidate indices. Every collision is checked against all bits.
Small mix(Small x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

std::vector<Vertex> explore(bool literal) {
    std::vector<Vertex> vertices;
    vertices.reserve(limit);
    std::vector<Index> slots(buckets, absent);
    auto insert = [&](Trace t) {
        if (!literal) t.b |= t.a;
        t.normalize();
        Vertex v(t);
        Index pos = mix(mix(v.lowA) ^ v.lowB ^ (Small(v.high) << 31)) & (buckets - 1);
        while (slots[pos] != absent) {
            if (vertices[slots[pos]].matches(v)) return slots[pos];
            pos = (pos + 1) & (buckets - 1);
        }
        if (vertices.size() >= limit) throw std::length_error("increase table capacity");
        slots[pos] = vertices.size();
        vertices.push_back(v);
        return slots[pos];
    };
    Word pair = (Word(9) << 64) | 0x8333983958d9b333ULL;
    Word a = 0, b = 0;
    for (unsigned t = 0; t < width; ++t) {
        a |= ((pair >> (2 * (t % 34))) & 1) << t;
        b |= ((pair >> (2 * (t % 34) + 1)) & 1) << t;
    }
    insert({a, b, false});
    for (Index i = 0; i < vertices.size(); ++i) {
        Trace t = vertices[i].trace();
        Word change = t.a | t.b;
        if (odd(change)) throw std::logic_error("unextendible state was queued");
        Word c = integral(change);
        for (unsigned k : {0, 1}) {
            Word ray = k ? c ^ mask : c;
            // No subsequent column can close when its toggle parity is odd.
            if (odd(ray | t.a)) continue;
            bool active = t.doubled || rotate(ray, 34) != ray;
            Index target = insert({ray, t.a, active});
            vertices[i].edges[k] = target;
        }
    }
    return vertices;
}

// Remove sinks, including the new sinks created at each step. In the result
// every vertex has an infinite continuation, and none has been lost.
std::vector<unsigned char> live(const std::vector<Vertex>& vertices) {
    Index n = vertices.size();
    std::vector<Index> ends(n + 1);
    std::vector<unsigned char> degree(n);
    std::vector<Index> queue;
    queue.reserve(n);
    for (Index i = 0; i < n; ++i) {
        for (Index w : vertices[i].edges) {
            if (w == absent) continue;
            ++degree[i];
            ++ends[w + 1];
        }
        if (!degree[i]) queue.push_back(i);
    }
    for (Index i = 1; i <= n; ++i) ends[i] += ends[i-1];
    std::vector<Index> predecessors(ends[n]);
    for (Index i = 0; i < n; ++i) {
        for (Index w : vertices[i].edges) {
            if (w != absent) predecessors[ends[w]++] = i;
        }
    }
    // Incrementing the write cursors converted start offsets to end offsets.
    for (Index q = 0; q < queue.size(); ++q) {
        Index w = queue[q];
        for (Index k = w ? ends[w-1] : 0; k < ends[w]; ++k) {
            Index v = predecessors[k];
            if (!--degree[v]) queue.push_back(v);
        }
    }
    return degree;
}

void print(Word x) {
    std::cout << std::hex << unsigned(x >> 64) << std::setw(16) << std::setfill('0')
              << Small(x) << std::dec;
}
}  // namespace

int main(int argc, char** argv) {
    bool literal = argc == 2 && std::string(argv[1]) == "--literal";
    if (argc > 1 && !literal) {
        std::cerr << "usage: continuations [--literal]\n";
        return 2;
    }
    auto vertices = explore(literal);
    auto degree = live(vertices);
    Index total = 0, active = 0, split = 0;
    for (Index i = 0; i < vertices.size(); ++i) {
        if (!degree[i]) continue;
        Trace t = vertices[i].trace();
        ++total;
        active += t.doubled;
        split += t.doubled && degree[i] == 2;
        std::cout << i << ' ' << t.doubled << ' ';
        print(t.a);
        std::cout << ' ';
        print(t.b);
        for (Index w : vertices[i].edges) {
            if (w == absent || !degree[w]) std::cout << " -1";
            else std::cout << ' ' << w;
        }
        std::cout << '\n';
    }
    std::cerr << "visited " << vertices.size() << ", live " << total
              << ", doubled " << active << ", doubled branch points " << split << '\n';
}
