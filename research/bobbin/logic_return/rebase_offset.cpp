// Necessary asynchronous test for the transition 5n -> m*n+d.
// The profile equations are in Rule30.BobbinLogicReturnRebaseOffset.
// Both witnesses must have strictly positive duration. The first fixes
// the unknown population unit, then the second fixes the multiplier.
#include "rebase_sweep.hpp"

namespace {
using namespace rebase;

struct Search {
    const int budget;
    Sweeper engine;
    Buffer a, b, c, d, saved;
    std::uint64_t inspected = 0, profiles = 0, matches = 0;

    explicit Search(int sweeps) : budget(sweeps) {}

    // Sweep the second input from scratch. Its entering phase is q,
    // since five copies of a charged unit have net shift zero.
    void five(const char *head, int size, int q, int s, const char *w,
              int width, int offset, int first) {
        ++profiles;
        int n = size + 5*width;
        if (n > capacity) throw std::length_error("five units exceeded buffer");
        char *x = c.data(), *y = d.data();
        std::memcpy(x, head, size);
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < width; ++j)
                x[size+i*width+j] = char('0'+(w[j]-'0'+i*s)%5);
        int p = q;
        for (int j = 1; j <= budget; ++j) {
            n = engine.sweep(p, x, n, y);
            std::swap(x, y);
            if (!n) return;
            if (n <= size+offset*width || (n-size)%width) continue;
            int total = (n-size)/width;
            if (p != (q+total*s)%5 || std::memcmp(x, head, size)) continue;
            if (std::memcmp(x+size, w, width) ||
                !staircase(x+size, n-size, width, s)) continue;
            ++matches;
            std::cout << "candidate " << q << ' ' << string(head, size)
                      << ' ' << s << ' ' << string(w, width) << ' ' << offset
                      << ' ' << total-offset << ' ' << first << ' ' << j << '\n';
        }
    }

    // The previous controller must form an exact prefix. Every positive
    // offset divides the remaining length. Its first block gives the
    // entire image of one unit, regardless of its original word length.
    void extend(const char *head, int size, int q, const char *tail, int n, int p, int t) {
        for (int offset = 1; offset <= n; ++offset) {
            if (n%offset) continue;
            int width = n/offset;
            for (int s = 1; s <= 4; ++s) {
                if ((q+s*offset)%5 != p || !staircase(tail, n, width, s)) continue;
                five(head, size, q, s, tail, width, offset, t);
            }
        }
    }

    void zero(const char *head, int size, int q) {
        ++inspected;
        char *x = a.data(), *y = b.data();
        int p = q, n = size, previous = -1, cursor = -1;
        std::memcpy(x, head, size);
        for (int t = 0; t < budget; ++t) {
            // The second input has its own independent budget. A repeated
            // first-input state therefore introduces no new test.
            if (n == previous && p == cursor && !std::memcmp(x, saved.data(), n)) return;
            if (!(t & (t+1))) {
                previous = n;
                cursor = p;
                std::memcpy(saved.data(), x, n);
            }
            n = engine.sweep(p, x, n, y);
            std::swap(x, y);
            if (!n) return;
            if (n > size && !std::memcmp(x, head, size))
                extend(head, size, q, x+size, n-size, p, t+1);
        }
    }

    void run(int width) {
        std::array<char, 16> v{};
        std::uint64_t words = 1;
        for (int length = 0; length <= width; ++length, words *= 5) {
            for (std::uint64_t i = 0; i < words; ++i) {
                auto r = i;
                for (int k = 0; k < length; ++k, r /= 5) v[k] = char('0'+r%5);
                for (int q = 0; q < 5; ++q) zero(v.data(), length, q);
            }
            std::cout << "width " << length << " states " << inspected << " profiles "
                      << profiles << " matches " << matches << std::endl;
        }
    }
};
}  // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 3) throw std::invalid_argument("expected width and sweep budget");
        int width = std::stoi(argv[1]), budget = std::stoi(argv[2]);
        if (width < 0 || width > 16 || budget < 1 || budget > 1000000)
            throw std::invalid_argument("expected width 0..16 and sweeps 1..1000000");
        Search(budget).run(width);
    } catch (const std::exception &e) {
        std::cerr << "incomplete search: " << e.what() << '\n';
        return 2;
    }
}
