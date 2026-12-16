// Exhaust the period-26 temporal columns compatible with the Rivet clock.
// Bit t of a word is the cell at tick t. All updates are circular in time.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Word = std::uint32_t;
using Layer = std::vector<std::pair<Word, Word>>;
constexpr Word mask = (1u << 26) - 1;
constexpr Word turn(Word x) { return (x >> 1) | ((x & 1) << 25); }
constexpr Word next(Word x) { return ((x << 1) & mask) | (x >> 25); }
constexpr Word west(Word c, Word r) { return turn(c) ^ (c | r); }

// Each optional 1 lies opposite a 1 in c, so it needs a 0 immediately
// afterward. Optional ones are independent subsets of a cycle.
static void choose(Word l, Word c, Word r, Word freeBits, Layer &out) {
    while (freeBits) {
        Word b = freeBits & -freeBits;
        freeBits ^= b;
        choose(l, c, r | b, freeBits & ~(turn(b) | next(b)), out);
    }
    if (west(c, r) != l || ((turn(r) ^ c) & r) != r)
        throw std::logic_error("invalid temporal successor");
    out.emplace_back(c, r);
}

static void extend(Word l, Word c, Layer &out) {
    Word d = turn(c) ^ l;
    if ((d & c) != c) return;
    // Where c is 0, r is fixed. Every such 1 forces another 1 next tick.
    Word fixed = d & ~c, forced = fixed | next(fixed);
    if ((forced & ~c) != fixed) return;
    Word blocked = next(forced & c);
    if (blocked & forced) return;
    choose(l, c, forced, c & ~(forced | blocked | turn(forced)), out);
}

int main() {
    constexpr Word drive = 0x266bffe, seam = 1u << 24;
    Layer frontier = {{west(drive, seam), drive}}, following;
    std::uint64_t total = 0;
    for (unsigned d = 1; d <= 114; ++d) {
        following.clear();
        for (auto [l, c] : frontier) extend(l, c, following);
        total += following.size();
        std::cout << d << " " << following.size() << " " << total << "\n";
        if (following.empty())
            return (d == 114 && total == 3624248) ? 0 : 1;
        frontier.swap(following);
    }
    return 1;
}
