// Independent finite search and replay for Rule30.DoublePortWindow.
// g++ -O3 -march=native -std=c++17 tests/native/double_port_search.cpp -o /tmp/double-port
// /tmp/double-port             checks every mask and all 64 logical inputs
// /tmp/double-port --search    also scans the headers and stored prefix
//
// Rays 0,1 are the C and B receivers respectively. Bit 27 is the
// highest allowed ray. The search never assumes an encoding of A.
// It asks for a common delay 0..63 at which the old B parity is
// present and the OR of rays 2,3 is nonzero exactly for nonzero A.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint32_t;
constexpr Word carrier = 0x804e37c;
constexpr Word baseMask = 0x64e5;
constexpr Word directPhases = 0x22dd;
constexpr int period = 2048;

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

constexpr Word tick(Word x) { return x ^ ((x >> 1) | (x >> 2)); }
constexpr Word run(Word x, int t) {
    for (int i = 0; i < t; ++i) x = tick(x);
    return x;
}
constexpr int bit(Word x, int i) { return (x >> i) & 1; }

struct Phase {
    std::array<Word,period> row{};
    std::array<std::array<int,2>,16> launch{};

    explicit Phase(Word seed) {
        Word x = seed;
        for (int i = 0; i < period; ++i) {
            row[i] = x;
            x = tick(x);
        }
        check(x == seed, "C ray does not return");
        for (auto& pair : launch) pair.fill(-1);
        for (int k = 0; k < 32; ++k) {
            int a = (32-k)%16, p = bit(row[64*k],1);
            check(launch[a][p] < 0, "repeated A,B phase");
            launch[a][p] = 64*k;
            check(bit(row[64*((k+1)%32)],1) == (p ^ (a!=0)), "B transition");
            // Flipping ray 0 stays on that ray forever. These two
            // checks cover both C parities for every physical sample.
            for (int d = 0; d < 28; ++d) {
                Word y = row[(64*k+period-80-d)%period];
                for (Word c = 0; c < 2; ++c)
                    check((((y^c) >> d) & 511) != 167, "spurious high marker");
            }
        }
    }

    int sample(int a, int p, int d) const {
        return bit(row[(launch[a][p]+d)%period],0);
    }
    Word header(int a, int p, int q, int d) const {
        return row[launch[a][p]] ^ (sample(a,p,d) ^ q);
    }
    // Return a mask iff the same physical read delay works on all
    // A,B states and reversing B always switches the C command.
    int mask(int d) const {
        int m = 0;
        for (int a = 0; a < 16; ++a) {
            int low = sample(a,0,d) ^ sample(a,0,d+64);
            int high = sample(a,1,d) ^ sample(a,1,d+64);
            if (low == high) return -1;
            m |= low << a;
        }
        return m;
    }
    int direct(int d) const {
        int n = 0;
        for (int a = 0; a < 16; ++a)
            n += (header(a,0,0,d) ^ header(a,1,0,d)) == 2;
        return n;
    }
};

// The lowest ray cannot affect any higher ray, so set it to zero.
// Also fix B even at A=0. Every full orbit visits that phase. We
// can evolve the remaining 27 bits with the very same recurrence.
std::vector<Word> survivors() {
    constexpr int batch = 4096;
    alignas(64) std::array<Word,batch> after{};
    std::vector<Word> result;
    for (Word start = 0; start < (1u<<26); start += batch) {
        for (int i = 0; i < batch; ++i)
            after[i] = run((start+i)<<1,64);
        for (int i = 0; i < batch; ++i) {
            Word x = after[i];
            if (x & 1) continue;
            int k = 1;
            for (; k < 32; ++k) {
                Word y = run(x,64);
                if (((x^y)&1) != (k!=16)) break;
                x = y;
            }
            if (k == 32 && x == ((start+i)<<1)) result.push_back(x<<1);
        }
    }
    return result;
}

void search() {
    const auto rows = survivors();
    check(rows.size() == 157, "wrong number of 32-command B cycles");
    std::array<int,2> found{};
    for (Word seed : rows) {
        std::uint64_t delays = ~std::uint64_t(0);
        Word x = seed;
        for (int k = 0; k < 32; ++k) {
            int p = bit(x,1);
            for (int d = 0; d < 64; ++d) {
                if (bit(x,1) != p || bool(x & 12) != (k%16 != 0))
                    delays &= ~(std::uint64_t(1)<<d);
                x = tick(x);
            }
        }
        if (!delays) continue;
        bool standard = seed == carrier;
        check(standard || seed == (run(carrier,63)^1), "unexpected B carrier");
        check(delays == (std::uint64_t(1) << (standard ? 63 : 0)), "gate delays");
        ++found[standard];
        Phase f(seed);
        int count = 0, best = 0;
        std::array<bool,65536> seen{};
        for (int d = 0; d < period; ++d) {
            int m = f.mask(d);
            check((m >= 0) == (d%64 == (standard ? 27 : 28)), "constant C delay");
            if (m < 0) continue;
            check(!seen[m], "duplicate fixed-delay mask");
            seen[m] = true;
            ++count;
            int direct = f.direct(d);
            check(direct == (standard ? 8 : ((d/64)%2 ? 10 : 6)), "one-cell phases");
            if (direct > best) best = direct;
        }
        check(count == 32, "fixed-delay coverage");
        std::cout << "Header 0x" << std::hex << seed << std::dec
                  << ", B gate +" << (standard ? 63 : 0)
                  << ", " << count << " fixed-delay masks, at most "
                  << best << " one-cell phases\n";
    }
    check(found[0] == 1 && found[1] == 1, "missing B gate carrier");
    std::cout << "Checked 2^26 upper words, 157 B launch cycles, 2 gate carriers\n";
}

void replay() {
    Phase f(carrier);
    check(f.mask(27) == baseMask, "default table");
    int delay[16][2][2]{}, window[16][2][2]{};
    int longest = 0, latest = 0;
    // Find each physical sample independently of the Lean implementation.
    for (int a = 0; a < 16; ++a)
        for (int t = 0; t < 2; ++t)
            for (int b = 0; b < 2; ++b) {
                int d = 0;
                while (d <= 8 && ((run(f.header(a,0,b,27),d) & 1)
                                || (run(f.header(a,1,b^t,27),d) & 1))) ++d;
                check(d <= 8, "cannot calibrate C");
                delay[a][t][b] = d;
                if (d > longest) longest = d;
                while (d <= 26 && ((run(f.header(a,0,b,27),d) & 3) != 0
                                 || (run(f.header(a,1,b^t,27),d) & 3) != 2)) ++d;
                check(d <= 26, "cannot calibrate B and C together");
                window[a][t][b] = d;
                if (d > latest) latest = d;
            }
    for (Word m = 0; m < 65536; ++m) {
        int t = 0, b[16]{};
        for (int a = 0; a < 16; ++a) t ^= bit(m^baseMask,a);
        for (int a = 1; a < 16; ++a) b[a] = b[a-1] ^ t ^ bit(m^baseMask,a);
        auto header = [&](int a, int p, int q) {
            return f.header(a,p,q ^ b[a] ^ (t&p),27);
        };
        for (int a = 0; a < 16; ++a)
            for (int p = 0; p < 2; ++p)
                for (int q = 0; q < 2; ++q) {
                    Word x = header(a,p,q);
                    Word y = run(x,63);
                    check(bit(x,1) == p && bit(y,1) == p, "B read");
                    check(bool(y & 12) == (a!=0), "nonzero gate");
                    int shortRead = delay[a][t][b[a]], both = window[a][t][b[a]];
                    int pair = ((a%8==4) ^ t) ? 21 : 23;
                    check(bit(run(x,shortRead),0) == q, "C read");
                    check((run(x,both) & 3) == Word(2*p+q), "paired read");
                    for (int d : {shortRead,both,pair})
                        check((run(x,d) ^ run(header(a,1-p,q),d)) == 2, "single write");
                    int next = (a+15)%16, debit = p ^ bit(m,a);
                    check(tick(y) == header(next,p ^ (a!=0),q ^ debit), "next port");
                    bool one = (x ^ header(a,1-p,q)) == 2;
                    check(one == (bit(directPhases,a)^t), "direct phase");
                }
    }
    check(longest == 8 && latest == 26, "unexpected delay bound");
    std::cout << "Checked 4,194,304 commands over 65,536 masks, max delays +8 and +26\n";
}

// Can two stored rows for the same table differ only on the B ray?
// Four commands before the first report the port begins at -48. At
// +48 it reaches site zero. Each subsequent prefix tick adds a low
// bit, with the same data in both rows every eighth tick. The highest
// differing ray is invariant under H, forwards and backwards. At the
// initial launch this forces equal A and opposite B, with C arbitrary.
void prefixSearch() {
    using Wide = std::uint64_t;
    struct Pair { Wide x, y; };
    auto advance = [](Wide x) { return x ^ ((x >> 1) | (x >> 2)); };
    Phase f(carrier);
    std::vector<Pair> pairs;
    for (int a = 0; a < 16; ++a)
        for (int q = 0; q < 2; ++q)
            for (int r = 0; r < 2; ++r)
                pairs.push_back({run(f.header(a,0,q,27),48), run(f.header(a,1,r,27),48)});
    // H permutes each finite right section. One joint cycle covers
    // every signed time. Dropping the lowest bit commutes with H, so
    // a candidate eliminated at this width has no surviving extension.
    for (int n = 1; n <= 35; ++n) {
        std::vector<Pair> keep;
        int launches = 0;
        for (Pair before : pairs)
            for (int b = 0; b <= (n%8 == 0); ++b) {
                Wide u = (advance(before.x)<<1) | b, v = (advance(before.y)<<1) | b;
                Wide x = u, y = v, t = 0;
                bool possible = false;
                do {
                    if ((x^y) == (Wide(2)<<n)) {
                        int d = (48+n+t)%64;
                        if (d == 0) ++launches;
                        if (d <= 26) possible = true;
                    }
                    x = advance(x);
                    y = advance(y);
                    ++t;
                } while (x != u || y != v || t%64 != 0);
                if (possible) keep.push_back({u,v});
            }
        pairs.swap(keep);
        if (n == 21) check(launches > 0, "missing short launch ambiguity");
        if (n == 22) check(launches == 0, "stored B launch ambiguity");
        if (n == 34) check(!pairs.empty(), "missing short window ambiguity");
    }
    check(pairs.empty(), "stored B window ambiguity");
    std::cout << "Same-table stored rows separate a B flip by 22 prefix cells "
                 "at launch, 35 through tick 26\n";
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--search")) {
        std::cerr << "usage: double-port [--search]\n";
        return 2;
    }
    replay();
    if (argc == 2) {
        search();
        prefixSearch();
    }
}
