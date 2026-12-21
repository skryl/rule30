// Grow a known prefix of a trit stream on the passive Q background.
// g++ -std=c++17 -O3 -march=native tail_charge.cpp -o /tmp/tail-charge
// /tmp/tail-charge A 23                 # four-bit Rotor seed
// /tmp/tail-charge B 19 150000          # longer bounded experiment
//
// A round repeats the named tile until a recent residual reappears
// exactly. Then one copy of the other tile starts a fresh round.
// The resulting schedule is set before any Rule 30 simulation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using std::string;
constexpr char Q[] = "200212201220";
struct Tile {
    unsigned width;
    std::uint32_t cells;
};
constexpr Tile A{14, 0x3e28}, B{20, 0xf8ba8};
constexpr unsigned history = 32;

struct Residual {
    string trits;
    // If the last ray is known zero one tick beyond the last trit,
    // the next ray can still use that zero in its next update.
    bool extra = false;

    bool operator==(const Residual &other) const {
        return extra == other.extra && trits == other.trits;
    }

    unsigned advance(Tile tile) {
        auto x = tile.cells;
        const auto width = tile.width;
        string out;
        out.reserve(trits.size()+width);
        auto tick = [&](unsigned q) {
            const unsigned pair = (x >> (width-2)) & 3;
            out += char('0'+std::min(2u, pair));
            x ^= (x << 1) | (x << 2) | ((1u << q)-1);
        };
        for (char c : trits) tick(c-'0');
        // At an open cut the first unresolved input can affect two
        // rays. A known leading one shields the second. Only emit
        // a final single high bit when it already forces trit 2.
        for (unsigned j = 0; j < width; ++j) {
            if (((x >> j) & 1) || extra) {
                tick(0);
                extra = false;
            } else {
                extra = true;
            }
        }
        unsigned start = 0;
        while (out.compare(start,12,Q) == 0) start += 12;
        out.erase(0,start);
        trits.swap(out);
        return start/12;
    }
};

unsigned number(const char *text) {
    std::size_t used;
    auto value = std::stoul(text,&used);
    if (text[used] || !value || value > 1000000)
        throw std::invalid_argument("expected a number from 1 to 1000000");
    return unsigned(value);
}
}

int main(int argc, char **argv) try {
    if (argc < 3 || argc > 4 || (string(argv[1]) != "A" && string(argv[1]) != "B"))
        throw std::invalid_argument("usage: tail-charge A|B rounds [trit limit]");
    const bool first = string(argv[1]) == "A";
    const auto run = first ? A : B, spacer = first ? B : A;
    const auto rounds = number(argv[2]), limit = argc == 4 ? number(argv[3]) : 200000;
    // Produced by Thirty.first from M0 after 33 pulses. The totals
    // below exclude those 33 pulses and the 594-ray entrance.
    Residual r{"2002020021220012122012201220202021202020"};
    unsigned gain = 0, width = 0;
    std::cout << "round copies period rays pulses trits extra\n";
    for (unsigned round = 0; round < rounds; ++round) {
        if (round) {
            gain += r.advance(spacer);
            width += spacer.width;
        }
        std::array<Residual,history> seen;
        seen[0] = r;
        for (unsigned i = 1; ; ++i) {
            if (i > 1000000 || width >= 100000000)
                throw std::runtime_error("search limit exceeded");
            gain += r.advance(run);
            width += run.width;
            if (r.trits.empty()) throw std::runtime_error("lost residual");
            unsigned period = 0;
            for (unsigned p = 1; p <= std::min(i,history); ++p) {
                if (r == seen[(i-p)%history]) {
                    period = p;
                    break;
                }
            }
            if (period || r.trits.size() >= limit) {
                std::cout << round << ' ' << i << ' ' << period << ' ' << width
                          << ' ' << gain << ' ' << r.trits.size() << ' ' << r.extra << '\n';
                if (r.trits.size() >= limit) return 0;
                break;
            }
            seen[i%history] = r;
        }
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
