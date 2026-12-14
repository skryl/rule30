// Independent finite replay of the two rank tables used by WatchBound.
// The Lean proof does not use this parser or this checker's result.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = __uint128_t;

void require(bool ok, const std::string &message) {
    if (!ok) throw std::runtime_error(message);
}

struct Node {
    int upper;
    int zero = -1;
    int one = -1;
};

struct Table {
    std::vector<Node> nodes;
    std::map<std::string, int> names;
    int root = -1;
    int depth = 0;
    std::uint64_t leaves = 0;

    int leaf(int r) {
        require(r >= 0 && r < 128, "bad leaf");
        nodes.push_back({r});
        return static_cast<int>(nodes.size()) - 1;
    }

    int fork(int cap, int left, int right) {
        require(cap == std::max(nodes.at(left).upper, nodes.at(right).upper),
                "incorrect subtree maximum");
        nodes.push_back({cap, left, right});
        return static_cast<int>(nodes.size()) - 1;
    }

    // Consume bytes sequentially. Check each skip distance only after
    // reconstructing the entire left branch from its own tags.
    int decode(const std::vector<int> &bytes, std::size_t &pos, int count) {
        int high = bytes.at(pos++);
        if (high < 128) return leaf(high);
        require(count > 0, "truncated depth");
        auto length = bytes.at(pos++);
        auto before = pos;
        int a = decode(bytes, pos, count - 1);
        require(pos - before == static_cast<std::size_t>(length), "bad offset");
        int b = decode(bytes, pos, count - 1);
        return fork(high - 128, a, b);
    }

    int expression(std::istream &in) {
        std::string tag;
        int param;
        require(bool(in >> tag), "incomplete tree");
        if (tag[0] == 't') return names.at(tag);
        require(bool(in >> param), "missing parameter");
        if (tag == ".leaf") return leaf(param);
        if (tag == ".fork") {
            int left = expression(in);
            int right = expression(in);
            return fork(param, left, right);
        }
        std::string hex;
        require(tag == "read" && bool(in >> hex) && hex.substr(0, 2) == "0x" &&
                hex.size() % 2 == 0, "bad encoding");
        std::vector<int> bytes;
        for (auto j = hex.size(); j > 2; j -= 2)
            bytes.push_back(std::stoi(hex.substr(j - 2, 2), nullptr, 16));
        std::size_t pos = 0;
        int result = decode(bytes, pos, param);
        require(pos == bytes.size(), "extra bytes");
        return result;
    }

    Table(const char *file, const std::string &name) {
        std::ifstream in(file);
        std::string line;
        const std::string marker = "noncomputable def ";
        while (std::getline(in, line)) {
            auto i = line.find(marker);
            if (i == std::string::npos) continue;
            auto a = i + marker.size(), b = line.find(" : Tree :=", a);
            if (b == std::string::npos) continue;
            std::string key = line.substr(a, b-a), text;
            while (std::getline(in, line) && !line.empty() && line[0] == ' ') {
                for (char c : line) text += c == '(' || c == ')' ? ' ' : c;
            }
            std::istringstream tokens(text);
            int node = expression(tokens);
            std::string extra;
            require(!(tokens >> extra), "leftover input");
            names.emplace(key, node);
        }
        root = names.at(name);
    }

    int upper(Word prefix, int width) const {
        int id = root;
        for (int i = 0; i < width; ++i) {
            const auto &n = nodes.at(id);
            if (n.zero < 0) return n.upper;
            id = (prefix >> i & 1) ? n.one : n.zero;
        }
        return nodes.at(id).upper;
    }

    void shape(int i, int w) {
        const auto &n = nodes.at(i);
        if (n.zero < 0) {
            require(w >= 8, "too short for the seven-bit fee");
            depth = std::max(depth, w);
            ++leaves;
            return;
        }
        shape(n.zero, w + 1);
        shape(n.one, w + 1);
    }
};

// Use the literal truth table on individual cells, with no bitwise
// expression or precomputed 4-step stencil shared with the Lean checker.
Word pass(Word x, int w) {
    std::array<unsigned char, 100> bits{};
    for (int i = 0; i < w + 4; ++i) bits[i+1] = (x >> i) & 1;
    for (int t = 0; t < 4; ++t) {
        bits[0] = t != 0;
        for (int i = w + 3 - t; i > 0; --i) {
            // Save this step separately so all neighbors are from one row.
            bits[i] |= ((30 >> (4*(bits[i-1]&1) + 2*(bits[i]&1) +
                                 (bits[i+1]&1))) & 1) << 1;
        }
        for (int i = 1; i <= w + 3 - t; ++i) bits[i] >>= 1;
    }
    Word result = 0;
    for (int i = w; i > 0; --i) result = (result << 1) + bits[i];
    return result;
}

struct Replay {
    const Table &tree;
    const bool pace;
    std::uint64_t checks = 0, pieces = 0;

    void compare(int j, Word x, int width) {
        const auto &source = tree.nodes.at(j);
        if (source.zero >= 0) {
            compare(source.zero, x, width + 1);
            compare(source.one, x + (Word(1) << width), width + 1);
            return;
        }
        ++pieces;
        const bool odd = x & 1;
        if (pace && odd) {
            require(source.upper > 0, "zero rank at a stop");
            return;
        }
        // All four possible incoming positions are free for an even
        // word. Prepending seven sites to an odd word fixes them all.
        int fee = pace ? (x % 128 != 50) : odd;
        for (int a = 0; a < (odd ? 1 : 16); ++a) {
            Word raw = odd ? 50 + 128*x : x + (Word(a) << width);
            int dest = tree.upper(pass(raw, width), width);
            ++checks;
            if ((pace && dest == 0) || source.upper >= dest + fee) continue;
            // The target maximum can mix incompatible high bits. If
            // necessary keep another input bit and try both possibilities.
            require(width < tree.depth, "transition failed at full depth");
            compare(j, x, width + 1);
            compare(j, x + (Word(1) << width), width + 1);
            break;
        }
    }
};

void verify(const char *file, const std::string &name, int bound, bool pace) {
    Table t(file, name);
    t.shape(t.root, 0);
    require(t.depth <= 88 && t.nodes.at(t.root).upper == bound, "bad bound or depth");
    Replay r{t, pace};
    r.compare(t.root, 0, 0);
    std::cout << name << " depth " << t.depth << ", " << t.leaves << " leaves, "
              << r.pieces << " prefixes, " << r.checks << " transitions, bound "
              << bound << '\n';
}
} // namespace

int main() {
    try {
        verify("Rule30/WatchTreePace.lean", "tempo", 122, true);
        verify("Rule30/WatchCertificate/Data.lean", "candidate", 87, false);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
