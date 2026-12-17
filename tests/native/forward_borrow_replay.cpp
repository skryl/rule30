// Independent replay of conditional arithmetic on the same two rays.
// g++ -O3 -march=native -std=c++17 tests/native/forward_borrow_replay.cpp -o /tmp/borrow
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>

using W = __uint128_t;
using U = uint64_t;
using Three = std::array<int, 3>;
constexpr Three roots[] = {{0, 0, 2}, {2, 1, 2}, {0, 2, 2}};
constexpr Three low[] = {{0, 2, 0}, {0, 0, 2}};
constexpr Three high[] = {{2, 0, 2}, {2, 2, 1}};
constexpr W mask(int n) { return (W(1) << n) - 1; }
constexpr int bit(W x, int i) { return int((x >> i) & 1); }
constexpr W tick(W x) { return x ^ ((x << 1) | (x << 2)); }
constexpr int pair_at(W x, int i) { return bit(x, i) + 2*bit(x, i+14); }
constexpr W patch(W x, int i, int d) {
    return (x & ~((W(1) << i) | (W(1) << (i+14))))
           | (W(d & 1) << i) | (W(d >> 1) << (i+14));
}
constexpr W literal(int d) { return patch(0x28651406fc2ee4ULL, 0, d ^ 3); }
constexpr W packet(int d) { return 0x35ba65 | (literal(d) << 22); }
constexpr W warm(W x) { return tick(x) ^ 1; }
constexpr W hot(W x) { return tick(x) ^ W((x & 1) ? 1 : 3); }
constexpr W prepare(W x) { return warm(hot(warm(hot(x)))); }
constexpr W seed(int h, int a, int b) {
    return W(h | 4) | (packet(a) << 4) | (prepare(packet(b)) << 80);
}
constexpr int middle(int s, int d) { return d ^ ((s || (d & 1)) ? 2 : 0); }
constexpr int update(int s, int d) { return s ? d : (d + 1) % 4; }
constexpr int control(int s, int d, int r) {
    return (!s && (d & 2)) ? (d & 1) && !(r & 2) : (s ^ (r >> 1));
}

// The inverse is solved directly from the forward equation. Carry
// labels are used only at the ends of a checked interval.
W previous(W x, int n, int state = 0) {
    int p = state == 1, q = state == 2;
    W y = 0;
    for (int j = 0; j < n; ++j) {
        int v = bit(x, j) ^ (p | q);
        y |= W(v) << j;
        p = q;
        q = v;
    }
    return y;
}

int finish(W y, int n) {
    return bit(y, n-1) ? 2 : bit(y, n-2);
}

bool start(int c, int k) {
    W y = 0x35ba65;
    int s = c == 2;
    for (int j = 0; j < 7; ++j) {
        int carry = j < 3 ? roots[c][j] : k % 3;
        if (j >= 3) k /= 3;
        y = previous(y, 22, carry);
        int want = j < 3 ? low[s][j] : j == 3 ? 0 : high[s][j-4];
        if (finish(y, 22) != want) return false;
    }
    return true;
}

bool local(int s, int d, int phase, int replacement) {
    W x = literal(d);
    Three out{};
    for (int j = 0; j < 7; ++j) {
        int carry = j < 3 ? low[s][j] : j == 3 ? 0 : high[s][j-4];
        x = previous(x, 54, carry);
        if (j < 4 && finish(x, 54) != 1+j%2) return false;
        if (j == 1 && (pair_at(x, 0) != ((d ^ 3) ^ (1 << s)) || bit(x, 2) != s)) return false;
        if (j == 2 && (pair_at(x, 0) != d || bit(x, 1) != s)) return false;
        if (j == 3 && phase == 4 && pair_at(x, 0) != middle(s, d)) return false;
        if (j + 1 == phase) x = patch(x, 0, replacement);
        if (j >= 4) out[j-4] = finish(x, 54);
        if (j == 5) {
            int value = phase == 3 ? update(s, replacement) : replacement ^ (1 << s);
            int next = phase == 3 ? bit(replacement, s) : control(s, d, replacement);
            if (pair_at(x, 0) != value || bit(x, 42) != next || bit(x, 53) != next) return false;
        }
    }
    int next = phase == 3 ? bit(replacement, s) : control(s, d, replacement);
    return next ? out == roots[2] : out == roots[0] || out == roots[1];
}

bool linked(int h, int a, int b) {
    constexpr int N = 117;
    W initial = seed(h, a, b) & mask(N);
    W y = initial;
    int s = h == 3;
    for (int phase = 1; phase <= 6; ++phase) {
        y = previous(y, N);
        if (phase == 4 && (y >> 80) != (packet(b) & mask(37))) return false;
        if (phase != 3 && phase != 4) continue;
        for (int r = 0; r < 4; ++r) {
            W z = patch(y, 26, r);
            for (int j = phase; j < 6; ++j) z = previous(z, N);
            int t = phase == 3 ? bit(r, s) : control(s, a, r);
            int result = phase == 3 ? update(s, r) : r ^ (1 << s);
            if (pair_at(z, 26) != result || bit(z, 79) != t || bit(z, 104) != t ||
                pair_at(z, 102) != ((b ^ 3) ^ (1 << t))) return false;
            for (int j = phase; j < 6; ++j) z = tick(z);
            if ((z & mask(N)) != patch(y, 26, r)) return false;
        }
    }
    if (pair_at(y, 26) != update(s, a) || bit(y, 79) != bit(a, s)) return false;
    for (int k = 0; k < 6; ++k) y = tick(y);
    return (y & mask(N)) == initial;
}

bool direct() {
    // Four increasing forward samples on the first 80 rays. This
    // specific input has a period much shorter than the general bound.
    constexpr int N = 80;
    constexpr U P = U(1) << 26;
    W x = seed(0, 3, 1) & mask(N);
    W goal[7] = {x};
    for (int k = 1; k <= 6; ++k) goal[k] = previous(goal[k-1], N);
    for (int phase : {2, 3, 4, 6}) {
        for (U t = 0; t < P - phase; ++t) x = tick(x);
        for (int k = phase; k >= 0; --k) {
            if ((x & mask(N)) != goal[k]) return false;
            if (k) x = tick(x);
        }
    }
    return pair_at(goal[2], 26) == 1 && pair_at(goal[3], 26) == 3 &&
           pair_at(goal[4], 26) == 1 && pair_at(goal[6], 26) == 0 && bit(goal[6], 79);
}

int main(int argc, char** argv) {
    for (int c = 0; c < 3; ++c)
        for (int k = 0; k < 81; ++k)
            if (!start(c, k)) return 1;
    for (int s = 0; s < 2; ++s)
        for (int d = 0; d < 4; ++d)
            for (int phase : {3, 4})
                for (int r = 0; r < 4; ++r)
                    if (!local(s, d, phase, r)) return 2;
    for (int h = 0; h < 4; ++h)
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b)
                if (!linked(h, a, b)) return 3;
    std::cout << "243 preamble cases, 64 local replacements, 64 linked pairs and 512 comparisons passed\n";
    if (argc == 2 && std::string_view(argv[1]) == "--direct") {
        if (!direct()) return 4;
        std::cout << "Four forward samples over 2^28 literal ticks on 80 rays passed\n";
    }
}
