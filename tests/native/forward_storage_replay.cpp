// Independent check of the two-write Rule 30 storage experiment.
// g++ -O3 -march=native -std=c++17 tests/native/forward_storage_replay.cpp
#include <cstdint>
#include <iostream>
#include <string_view>

using Word = __uint128_t;
using U = uint64_t;

constexpr Word mask(int n) { return (Word(1) << n) - 1; }
constexpr Word tick(Word x) { return x ^ ((x << 1) | (x << 2)); }
constexpr int bit(Word x, int i) { return int((x >> i) & 1); }
constexpr int get(Word x, int j) { return bit(x, j+7) + 2*bit(x, j+29); }
constexpr Word put(Word x, int j, int d) {
    return (x & ~((Word(1) << (j+7)) | (Word(1) << (j+29))))
           | (Word(d & 1) << (j+7)) | (Word(d >> 1) << (j+29));
}
constexpr Word raw(int d) { return put(0x320425890721aULL, 0, d); }
constexpr Word seed(int h, int a, int b) {
    return (0x1a9 | ((h & 1) << 1) | ((h >> 1) << 4)) | (raw(a) << 9)
           | ((tick(tick(raw(b))) & mask(50)) << 59);
}

// Solve x[j] = y[j] XOR (y[j-1] OR y[j-2]) for y on the prefix.
Word previous(Word x, int n, int incoming = 0) {
    Word y = 0;
    int p = incoming == 1, q = incoming == 2;
    for (int j = 0; j < n; ++j) {
        int v = bit(x, j) ^ (p | q);
        y |= Word(v) << j;
        p = q;
        q = v;
    }
    return y;
}

bool local(int s, int d, int edit) {
    auto a = previous(raw(d), 50);
    auto b = previous(a, 50, 2*s);
    if (get(a, 0) != d || get(b, 0) != (d ^ (1 << s)) || bit(b, 0) != s) return false;
    if ((a >> 48) || (b >> 48)) return false;
    Word after = put(b, 0, edit);
    int v = bit(edit, s);
    for (int p = 0; p < 3; ++p) {
        Word c = previous(after, 50, p);
        if (c >> 48) return false;
        for (int q = 0; q < 3; ++q) {
            Word e = previous(c, 50, q);
            if (bit(e, 38) != v || bit(e, 49) != v || (!v && bit(e, 48))) return false;
        }
    }
    return true;
}

bool two(int h, int a, int b) {
    Word x = seed(h, a, b);
    int s = h != 3;
    Word y = previous(previous(x, 109), 109);
    if (bit(y, 8) != s || bit(y, 9) != s || get(y, 9) != (a ^ (1 << s)) ||
        (y >> 59) != raw(b) || (tick(tick(y)) & mask(109)) != x) return false;
    for (int e = 0; e < 4; ++e) {
        Word z = put(y, 9, e);
        int next = bit(e, s);
        Word r = previous(previous(z, 109), 109);
        if (bit(r, 58) != next || bit(r, 59) != next || get(r, 59) != (b ^ (1 << next)) ||
            (tick(tick(r)) & mask(109)) != z) return false;
    }
    return true;
}

bool direct() {
    // On this input the first 89 rays return much sooner than the
    // uniform bound. These rays include both bits at both addresses.
    constexpr Word live = mask(89);
    constexpr U period = U(1) << 30;
    Word x = seed(1, 1, 1) & live;
    Word goal[5] = {x};
    for (int j = 1; j <= 4; ++j) goal[j] = previous(goal[j-1], 89);
    for (int n = 1; n <= 2; ++n) {
        for (U t = 0; t < period - 2*n; ++t) x = tick(x);
        for (int j = 2*n; j >= 0; --j) {
            if ((x & live) != goal[j]) return false;
            if (j) x = tick(x);
        }
    }
    std::cout << "Two direct sweeps over " << 2*period << " ticks on rays 0 to 88.\n";
    return true;
}

int main(int argc, char** argv) {
    bool full = argc == 2 && std::string_view(argv[1]) == "--direct";
    if (argc != 1 && !full) return 2;
    for (int s = 0; s < 2; ++s)
        for (int d = 0; d < 4; ++d)
            for (int e = 0; e < 4; ++e)
                if (!local(s, d, e)) return 1;
    for (int h = 0; h < 4; ++h)
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b)
                if (!two(h, a, b)) return 1;
    std::cout << "Verified 288 local cases and 64 two-record inputs with 256 substitutions.\n";
    if (full && !direct()) return 1;
}
