// Pipe "python3 dual.py --cases" into this program.
// Compile with g++ -std=c++17 -O3 -march=native.
#include <array>
#include <cstdint>
#include <iostream>

// Four generated labels, first ray in the low bit.
using U = uint64_t;
constexpr U label[] = {28418207376, 28418207822, 30743053234, 30743049723};
constexpr bool bit(U x, int i) { return (x >> i) & 1; }
constexpr U mask(int n) { return (U(1) << n) - 1; }
constexpr U cell(U x, int i, bool b) { return (x & ~(U(1) << i)) | (U(b) << i); }

// A bit slice holds this cell for all 256 opcodes. There is no
// dependence between its four 64-bit pieces.
struct alignas(32) Slice {
    U word[4] = {};
    bool get(unsigned f) const { return bit(word[f / 64], f % 64); }
    void set(unsigned f) { word[f / 64] |= U(1) << (f % 64); }
    void fill(bool b) { for (auto& x : word) x = b ? ~U(0) : 0; }
    bool all(bool b) const {
        for (auto x : word) if (x != (b ? ~U(0) : 0)) return false;
        return true;
    }
    bool operator==(const Slice& other) const {
        for (int j = 0; j < 4; ++j) if (word[j] != other.word[j]) return false;
        return true;
    }
};

using Row = std::array<Slice, 110>;
using Label = std::array<Slice, 40>;

// Solve y[i] = x[i] XOR (x[i-1] OR x[i-2]) from the low end.
// Boundary 0, 1, 2 means the two bits just outside this window,
// in increasing ray order, are 00, 10, 01. The pair 11 is equivalent
// to 01. Each of the six calls chooses its own boundary.
void previous(const Row& y, Row& x, int boundary) {
    Slice p, q;
    p.fill(boundary == 1);
    q.fill(boundary == 2);
    for (int j = 0; j < 110; ++j) {
        for (int l = 0; l < 4; ++l)
            x[j].word[l] = y[j].word[l] ^ (p.word[l] | q.word[l]);
        p = q;
        q = x[j];
    }
}

U tick(U x) { return (x ^ ((x << 1) | (x << 2))) & mask(35); }

bool direct(U head, bool target, bool control) {
    // Search a short closed prefix for its first exact return.
    const U x = head & mask(35);
    U w = x, y = x, z = x;
    for (int t = 1; t <= (1 << 19); ++t) {
        w = y;
        y = z;
        z = tick(z);
        if (z == x) {
            if (t < 3 || bit(w, 32) != target || bit(w, 34) != control ||
                bit(y, 32) == bit(x, 32)) return false;
            for (bool v : {false, true}) {
                U a = cell(w, 32, v);
                if (bit(tick(a), 32) != (v ^ !control) ||
                    bit(tick(tick(a)), 32) != (v ^ control)) return false;
            }
            return true;
        }
    }
    return false;
}

bool check(Row& input, U head, bool target, bool control, bool probe, bool gate) {
    const unsigned arg = unsigned(control) + 2 * unsigned(bit(head, 32));
    Label expected;
    for (unsigned f = 0; f < 256; ++f) {
        U out = label[(f >> (2 * arg)) & 3];
        for (int j = 0; j < 40; ++j)
            if (bit(out, j)) expected[j].set(f);
    }
    for (int j = 0; j < 40; ++j) input[j].fill(bit(head, j));
    if (!direct(head, target, control)) return false;
    std::array<Row, 7> row;
    row[0] = input;
    for (int k = 0; k < 729; ++k) {
        int n = k;
        for (int r = 0; r < 6; ++r, n /= 3)
            previous(row[r], row[r + 1], n % 3);
        if (gate && !row[1][14].all(target)) return false;
        const auto& y = row[2];
        if (!y[30].all(!control) || !y[31].all(false) ||
            !y[32].all(target) || !y[34].all(control)) return false;
        for (int j = 0; j < 40; ++j)
            if (!(row[6][70 + j] == expected[j])) return false;
        if (probe) {
            row[2][32].fill(false);
            n = k / 9;
            for (int r = 2; r < 6; ++r, n /= 3)
                previous(row[r], row[r + 1], n % 3);
            for (int j = 0; j < 40; ++j)
                if (row[6][70 + j].get(0x9c) != bit(label[0], j)) return false;
        }
    }
    return true;
}

bool input_cases(Row& input) {
    for (int f = 0; f < 256; ++f) {
        for (int s = 0; s < 4; ++s) {
            U hi, lo;
            if (!(std::cin >> std::hex >> hi >> lo) || hi > mask(46)) return false;
            for (int j = 40; j < 110; ++j) {
                bool b = j < 64 ? bit(lo, j) : bit(hi, j - 64);
                if (s == 0 && b) input[j].set(f);
                if (b != input[j].get(f)) return false;
            }
        }
    }
    return (std::cin >> std::ws).peek() == EOF;
}

int main() {
    Row input;
    if (!input_cases(input)) {
        std::cerr << "Supply all 1024 packets from python3 dual.py --cases.\n";
        return 2;
    }
    for (U word : label) {
        for (int s = 0; s < 4; ++s) {
            bool a = bit(s, 0), b = bit(s, 1);
            U header = cell(cell(word, 12, a), 32, b);
            if (!check(input, header, a ^ b, a, s == 1, false)) {
                std::cerr << "Failed on literal input " << s << ", label " << word << "\n";
                return 1;
            }
        }
    }
    for (int s = 0; s < 4; ++s) {
        for (bool c : {false, true}) {
            bool a = bit(s, 0), b = bit(s, 1);
            bool y = c ? (a || b) : !(a || b);
            if (!check(input, cell(label[s], 14, c), y, y ^ b, false, true)) {
                std::cerr << "Failed on selector " << c << ", input " << s << "\n";
                return 1;
            }
        }
    }
    std::cout << "Verified 24 heads x 729 boundaries x 256 opcodes = 4478976 transfers.\n"
              << "Verified 2916 clear probes, 24 direct prefix returns and 48 direct edits.\n";
}
