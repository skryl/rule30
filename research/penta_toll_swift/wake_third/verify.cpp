// Packed replay of 1,200,050 steps, then exact reuse of the checked
// 40-step cycle. Build instructions are in the accompanying README.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace {
using Bits = std::uint64_t;
constexpr int J = 842463;
constexpr int Limit = J + 38;  // Every sensor bit through the last candidate.
constexpr int Words = Limit / 64 + 1;
constexpr int Anchor = 1200010;
constexpr int D = 16847632;
constexpr int Last = 17690097 + 35;
constexpr Bits Background[] = {7, 19, 123, 18, 126};
alignas(64) Bits front[Words + 8], back[Words + 8], cycle[40][Words + 1];

void require(bool condition, const char* description) {
    if (!condition) {
        std::fprintf(stderr, "Verification failed for %s\n", description);
        std::exit(1);
    }
}

void advance(const Bits* __restrict old, Bits* __restrict next) {
    for (int i = 0; i < Words; ++i) {
        Bits x = old[i], w = old[i - 1];
        next[i] = ((x << 2) | (w >> 62)) ^ (x | (x << 1) | (w >> 63));
    }
}

void toggle(Bits* row, int j) {
    row[j / 64] ^= Bits(1) << (j % 64);
}

void capture(int b, int c, int count, char** extra) {
    Bits* x = front + 8;
    Bits* y = back + 8;
    std::memset(x, 7, Words * sizeof(Bits));
    for (int j : {3, 17, 19}) toggle(x, j);
    if (b) toggle(x, 5);
    if (c) toggle(x, 12);
    for (int i = 0; i < count; ++i) {
        int j = std::atoi(extra[i]);
        require(115 <= j && j <= Limit, "an eastern change outside the literal input");
        toggle(x, j);
    }
    for (int t = 0; t < Anchor + 40; ++t) {
        if (t >= Anchor) std::copy_n(x, Words, cycle[t - Anchor]);
        // Only columns -2 and -1 are needed beyond the stored region.
        x[-1] = (Background[t % 5] >> 6) << 62;
        advance(x, y);
        std::swap(x, y);
    }
    // Comparison covers the whole represented half-line and the
    // western background also repeats. No eastern bit can feed back.
    require(std::equal(x, x + Words, cycle[0]), "40-tick prefix equality");
}

Bits read(int t, int j, int width = 1) {
    const Bits* x = cycle[(t - Anchor) % 40];
    require(t >= Anchor && j + width - 1 <= Limit, "read range");
    if (j < 0) {
        Bits v = 0;
        for (int i = width - 1; i >= 0; --i) {
            int k = j + i;
            Bits bit = k < 0 ? (Background[t % 5] >> ((k + 24) % 8)) & 1
                             : (x[k / 64] >> (k % 64)) & 1;
            v = (v << 1) | bit;
        }
        return v;
    }
    Bits bits = x[j / 64] >> (j % 64);
    if (j % 64 != 0) bits |= x[j / 64 + 1] << (64 - j % 64);
    return bits & ((Bits(1) << width) - 1);
}

void replay(int b, int c) {
    int q = b + 2 * c;
    int head = 610 + 5 * q;
    int e = !read(head + 16846960, J);
    int edit = head + 16847002 + 20 * (1 - e);
    require(read(edit, J - 2) == 1, "selected physical borrow");
    int states[8], flags[8], borrows[8];
    for (int m = 0; m < 8; ++m) {
        int t = 16847616 + 5 * m;
        states[m] = int(read(t, 91) + 2 * read(t, 114) + 4 * read(t, J + 2));
        borrows[m] = int(read(t - 4, J - 2));
        flags[m] = int(read(t + 1, J + 3));
    }
    // The comparison changes only ray J-2 once. Its entire causal
    // effect through J+3 is in six bits. Their two western neighbors
    // are exactly the original ones, since no bit travels west in j.
    Bits changed = read(edit, J - 2, 6) ^ 1;
    int ordinary = 0, altered = 0, marks = 0;
    for (int t = edit; t <= Last; ++t) {
        if (t >= D + 41) { // Earlier windows are wholly in periodic background.
            for (int k = 0; k < 8; ++k) {
                int j = t - D - 41 - 5 * k;
                if (j < 0 || read(t, j - 22, 23) != 0x7ba589) continue;
                ++marks;
                require(j + 42 == J + 3, "unique spatial marker");
                if (read(t, j + 42)) {
                    require(ordinary == 0, "a single ordinary report");
                    ordinary = t;
                }
                if (changed >> 5) {
                    require(altered == 0, "a single changed report");
                    altered = t;
                }
            }
        }
        Bits ext = (changed << 2) | read(t, J - 4, 2);
        changed = (ext ^ ((ext >> 1) | (ext >> 2))) & 63;
    }
    require(marks == 2 && ordinary && altered, "both stationary reports");
    std::printf("%d%d %d %d %d %d ", b, c, e, ordinary, altered, edit);
    for (int v : states) std::printf("%d", v);
    std::putchar(' ');
    for (int v : borrows) std::printf("%d", v);
    std::putchar(' ');
    for (int v : flags) std::printf("%d", v);
    std::putchar('\n');
    std::fflush(stdout);
}
} // namespace

int main(int argc, char** argv) {
    for (int c = 0; c < 2; ++c) {
        for (int b = 0; b < 2; ++b) {
            capture(b, c, argc - 1, argv + 1);
            replay(b, c);
        }
    }
}
