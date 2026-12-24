// Read a shared binary queue from the ProductDigit Python compiler.
// Nodes 0, 1 and 2 stand for the empty word, a low and a high.
// Every other node concatenates two earlier nodes. Only literal
// five-appendant sweeps act on these strings.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Id = std::uint32_t;
using Count = __uint128_t;

Count sum(Count a, Count b) {
    if (a + b < a) throw std::overflow_error("count exceeds 128 bits");
    return a + b;
}

std::string decimal(Count n) {
    std::string s;
    do {
        s += char('0' + n % 10);
        n /= 10;
    } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}

Id read32() {
    unsigned char b[4];
    if (!std::cin.read(reinterpret_cast<char*>(b), 4))
        throw std::runtime_error("incomplete input");
    return Id(b[0]) | Id(b[1]) << 8 | Id(b[2]) << 16 | Id(b[3]) << 24;
}

struct Node {
    Count length, highs;
    Id a, b;
    unsigned shift;
};

struct Queue {
    std::vector<Node> nodes = {{0,0,0,0,0}, {1,0,0,0,1}, {1,1,0,0,1}};

    Id add(Id a, Id b) {
        if (nodes.size() >= UINT32_MAX) throw std::overflow_error("too many nodes");
        const auto &x = nodes.at(a), &y = nodes.at(b);
        nodes.push_back({sum(x.length, y.length), sum(x.highs, y.highs),
                         a, b, (x.shift + y.shift) % 5});
        return Id(nodes.size()-1);
    }

    void labels(Id i, unsigned p, std::string &out) const {
        const auto &x = nodes[i];
        if (!x.highs) return;
        if (i == 2) {
            out += char('0' + p);
            return;
        }
        labels(x.a, p, out);
        labels(x.b, (p + nodes[x.a].shift) % 5, out);
    }
};

struct Sweep {
    const Queue &in;
    Queue out;
    std::vector<std::array<Id,5>> cache;
    std::vector<Id> pairs;
    std::array<Id,5> rules;

    // Hash collisions only select a probe location. Both indices must match.
    Id &slot(Id a, Id b) {
        auto mask = pairs.size() - 1;
        auto key = std::uint64_t(a) << 32 | b;
        key = (key ^ (key >> 23)) * 0x2127599bf4325c37ULL;
        auto k = (key ^ (key >> 47)) & mask;
        while (Id i = pairs[k]) {
            if (out.nodes[i].a == a && out.nodes[i].b == b) break;
            k = (k+1) & mask;
        }
        return pairs[k];
    }

    Id join(Id a, Id b) {
        if (!a || !b) return a ? a : b;
        if (2*out.nodes.size() >= pairs.size()) {
            pairs.assign(2*pairs.size(), 0);
            for (Id i = 3; i < out.nodes.size(); ++i)
                slot(out.nodes[i].a, out.nodes[i].b) = i;
        }
        auto &id = slot(a, b);
        if (!id) id = out.add(a, b);
        return id;
    }

    explicit Sweep(const Queue &q) : in(q), cache(q.nodes.size()) {
        std::size_t size = 64;
        while (size < 2*cache.size()) size *= 2;
        pairs.resize(size);
        out.nodes.reserve(cache.size());
        int i = 0;
        for (std::string s : {"10000", "00100", "01000", "0", "00110"}) {
            Id v = 0;
            for (char c : s) v = join(v, c == '0' ? 1 : 2);
            rules[i++] = v;
        }
    }

    Id emit(Id i, unsigned p) {
        if (i < 3) return i == 2 ? rules[p] : 0;
        auto &saved = cache[i][p];
        if (!saved) {
            const auto &x = in.nodes[i];
            Id left = emit(x.a, p);
            Id right = emit(x.b, (p + in.nodes[x.a].shift) % 5);
            saved = join(left, right) + 1;
        }
        return saved - 1;
    }
};

int main() try {
    std::ios::sync_with_stdio(false);
    const Id count = read32();
    Id root = read32();
    const Id sweeps = read32(), terminal = read32();
    if (count < 3 || root >= count || terminal > 1)
        throw std::runtime_error("invalid input header");
    Queue queue;
    for (Id i = 3; i < count; ++i) {
        Id a = read32(), b = read32();
        if (!a || !b || a >= i || b >= i) throw std::runtime_error("invalid concatenation");
        queue.add(a, b);
    }

    Count time = 0, generation = 0;
    std::cout << "initial bits " << decimal(queue.nodes[root].length) << '\n';
    for (;;) {
        const auto &row = queue.nodes[root];
        unsigned cursor = (time % 5 + row.shift) % 5;
        std::string labels;
        if ((!terminal && generation == sweeps) || (terminal && row.highs == 1))
            queue.labels(root, time % 5, labels);
        // Rear zero with a single high at phase zero reproduces that
        // same state forever. An empty binary queue is an exact stop.
        if (terminal ? !row.length || (cursor == 0 && labels == "0") : generation == sweeps) {
            std::cout << "sweeps " << decimal(generation) << " commands " << decimal(time)
                      << " rear " << cursor << " highs " << decimal(row.highs) << '\n';
            if (terminal) std::cout << (row.length ? "live" : "empty") << '\n';
            else std::cout << labels << '\n';
            break;
        }
        Sweep next(queue);
        root = next.emit(root, time % 5);
        time = sum(time, row.length);
        generation = sum(generation, 1);
        queue = std::move(next.out);
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
