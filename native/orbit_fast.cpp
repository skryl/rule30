// Exact Rule 30 light-cone samples. Bit j after t ticks denotes site j+t.
// The live interval shrinks on the right by two sites per tick. In this
// frame a suffix of all zeroes stays zero, so we can skip those words.
#include "simd.hpp"
#include <algorithm>
#include <charconv>
#include <iostream>

namespace {
using namespace simd;
using Row = std::vector<U>;

U natural(const char *s) {
    U n;
    auto stop = s + std::strlen(s);
    auto parsed = std::from_chars(s, stop, n);
    if (parsed.ec != std::errc{} || parsed.ptr != stop)
        throw std::invalid_argument("expected a nonnegative integer");
    return n;
}

template<class V>
__attribute__((always_inline)) inline void advance(U *x, U words, U width, U ticks) {
    constexpr U lanes = sizeof(V) / sizeof(U);
    // Width zero denotes the infinite blank suffix. No information enters
    // from the left in this frame, and the eastern zeros stay zero forever.
    const bool fixed = width == 0;
    for (U t = 0; t < ticks; ++t) {
        if (!fixed) width -= 2;
        U end = fixed ? words : std::min(words, (width+63)/64);
        for (U i = 0; i < end; i += lanes) {
            V now, right;
            std::memcpy(&now, x+i, sizeof(V));
            std::memcpy(&right, x+i+1, sizeof(V));
            V next = now ^ ((now >> 1) | (right << 63) | (now >> 2) | (right << 62));
            std::memcpy(x+i, &next, sizeof(V));
        }
    }
}

void scalar(U *x, U w, U n, U t) { advance<U>(x,w,n,t); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void avx2(U *x, U w, U n, U t) {
    advance<V256>(x,w,n,t);
}
__attribute__((target("avx512f"))) void avx512(U *x, U w, U n, U t) {
    advance<V512>(x,w,n,t);
}
#else
constexpr auto avx2 = scalar, avx512 = scalar;
#endif
// Restore a western strip given the column at zero and a terminal row.
// Each lane holds 64 successive ticks. The unknown left column is the
// next-time center XOR (center OR right), including word boundaries.
// With moving addresses j-t, replace next-time center by next-time
// right. The last row then begins at address zero, one step to the
// right of the first output column.
template<class V>
__attribute__((always_inline)) inline void inverse(
        U *a, U *b, U ticks, const std::string &terminal, std::string &out, bool moving) {
    constexpr U lanes = sizeof(V)/sizeof(U);
    const U word = ticks/64, high = U(1) << (ticks%64);
    U r = 0;
    if (moving) {
        if (terminal[0] == '1') b[word] |= high;
        r = 1 % terminal.size();
    }
    for (U j = out.size(); j > 0; --j) {
        a[word] = (a[word] & (high-1)) | (terminal[r] == '1' ? high : 0);
        if (++r == terminal.size()) r = 0;
        out[j-1] = char('0'+(a[0]&1));
        for (U i = 0; i <= word; i += lanes) {
            V now, later, right;
            std::memcpy(&now, a+i, sizeof(V));
            std::memcpy(&later, (moving ? b : a)+i+1, sizeof(V));
            std::memcpy(&right, b+i, sizeof(V));
            V earlier = moving ? right : now;
            V left = ((earlier >> 1) | (later << 63)) ^ (now | right);
            std::memcpy(b+i, &left, sizeof(V));
        }
        std::swap(a,b);
    }
}

void west(U *a, U *b, U t, const std::string &last, std::string &out, bool moving) {
    inverse<U>(a,b,t,last,out,moving);
}
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) void west2(
        U *a, U *b, U t, const std::string &last, std::string &out, bool moving) {
    inverse<V256>(a,b,t,last,out,moving);
}
__attribute__((target("avx512f"))) void west512(
        U *a, U *b, U t, const std::string &last, std::string &out, bool moving) {
    inverse<V512>(a,b,t,last,out,moving);
}
#else
constexpr auto west2 = west, west512 = west;
#endif

// With an initially blank east half, first run the site's right neighbor
// forward. At tick t, site zero is stored at n-t in the moving frame.
// The rightmost possible one is at index n. Site one at tick n-1 only
// needs predecessors through 2*(n-t), so trim both sides of the cone.
void drive_east(std::string backend, const std::string &commands, Row &b) {
    auto update = select_backend(backend, scalar, avx2, avx512);
    U n = commands.size();
    Row x(n/64+9);
    for (U t = 0; t < n; ++t) {
        U p = n-t, base = p/64;
        if ((x[(p+1)/64] >> ((p+1)%64)) & 1)
            b[t/64] |= U(1) << (t%64);
        if (commands[t] == '1') x[base] |= U(1) << (p%64);
        else x[base] &= ~(U(1) << (p%64));
        update(x.data()+base, n/64+1-base, 2*p+1-base*64, 1);
    }
}

// A stationary bank compares one word at consecutive starting sites.
// First test up to 16 final bits for 64 starts at once. Then verify every
// packed word of surviving candidates, including the partial final word.
U read64(const Row &row, U bit) {
    U v = row[bit/64] >> (bit%64);
    if (bit%64) v |= row[bit/64+1] << (64-bit%64);
    return v;
}

U first_port(const Row &row, U base, U count, const std::string &word, const Row &pattern) {
    const U n = word.size(), last_mask = none >> ((64-n%64)%64);
    for (U offset = 0; offset < count; offset += 64) {
        U matches = none >> (64-std::min<U>(64, count-offset));
        for (U j = 0; matches && j < std::min<U>(16, n); ++j) {
            U k = n-1-j;
            U field = read64(row, base+offset+k);
            matches &= word[k] == '1' ? field : ~field;
        }
        while (matches) {
            U port = offset+__builtin_ctzll(matches);
            U k = 0;
            for (; k+1 < pattern.size(); ++k)
                if (read64(row, base+port+64*k) != pattern[k]) break;
            if (k+1 == pattern.size() &&
                (read64(row, base+port+64*k) & last_mask) == pattern[k])
                return port;
            matches &= matches-1;
        }
    }
    return count;
}

int rewind_strip(std::string backend, U width, bool driven, bool moving) {
    auto fill = select_backend(backend, west, west2, west512);
    std::string commands, terminal, neighbor;
    if (!std::getline(std::cin, commands) ||
        (moving && (!std::getline(std::cin, neighbor) || neighbor.size() != commands.size() ||
                    neighbor.find_first_not_of("01") != std::string::npos)) ||
        !std::getline(std::cin, terminal) ||
        commands.find_first_not_of("01") != std::string::npos || terminal.empty() ||
        terminal.find_first_not_of("01") != std::string::npos || width > std::string().max_size())
        throw std::invalid_argument("expected binary drive and nonempty terminal row");
    Row a(commands.size()/64+9), b(a.size());
    for (U t = 0; t < commands.size(); ++t)
        if (commands[t] == '1') a[t/64] |= U(1) << (t%64);
    for (U t = 0; t < neighbor.size(); ++t)
        if (neighbor[t] == '1') b[t/64] |= U(1) << (t%64);
    if (driven) drive_east(backend, commands, b);
    std::string out(width,'0');
    fill(a.data(), b.data(), commands.size(), terminal, out, moving);
    std::cout << backend << '\n' << out << '\n';
    return 0;
}
} // namespace

int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc == 4) {
        const std::string mode(argv[2]);
        if (mode == "--west" || mode == "--west-driven" || mode == "--west-moving")
            return rewind_strip(argv[1], natural(argv[3]), mode == "--west-driven",
                                mode == "--west-moving");
    }
    const bool temporal = argc >= 4 && std::string(argv[2]) == "--column";
    const bool rays = argc >= 4 && std::string(argv[2]) == "--rays";
    const bool scan = temporal || rays || (argc >= 4 && std::string(argv[2]) == "--first");
    const bool suffix = argc == 3 && std::string(argv[2]) == "--suffix";
    const bool wires = argc == 3 && std::string(argv[2]) == "--wires";
    const bool ports = argc >= 3 && std::string(argv[2]) == "--ports";
    int pos_arg = ports ? 5 : (wires || suffix ? 3 : (scan ? 4 : 2));
    if (argc < pos_arg || (argc-pos_arg)%3 != 0)
        throw std::invalid_argument("usage: orbit_fast backend [--first word | --column word | --rays word | --ports count word] [--flip tick ray]... or backend (--west|--west-driven|--west-moving) width or backend (--wires|--suffix)");
    struct Edit { U tick, ray; };
    std::vector<Edit> changes;
    for (int i = pos_arg; i < argc; i += 3) {
        if (std::string(argv[i]) != "--flip")
            throw std::invalid_argument("expected --flip tick ray");
        changes.push_back({natural(argv[i+1]), natural(argv[i+2])});
    }
    std::sort(changes.begin(), changes.end(), [](Edit a, Edit b) { return a.tick < b.tick; });
    std::string backend = argv[1];
    auto update = select_backend(backend, scalar, avx2, avx512);
    std::string bits;
    if (!(std::cin >> bits) || bits.find_first_not_of("01") != std::string::npos)
        throw std::invalid_argument("expected binary initial cone");
    U width = bits.size(), last = 0, time = 0;
    for (const auto &e : changes)
        if (e.tick > width/2 || e.ray >= width-2*e.tick)
            throw std::invalid_argument("flip outside the cone");
    Row row((width+63)/64+8);
    for (U i = 0; i < width; ++i) {
        if (bits[i] == '1') {
            row[i/64] |= U(1) << (i%64);
            last = i/64+1;
        }
    }
    std::size_t next = 0;
    auto edit = [&]() {
        while (next < changes.size() && changes[next].tick == time) {
            U ray = changes[next++].ray;
            row[ray/64] ^= U(1) << (ray%64);
            last = std::max(last, ray/64+1);
        }
    };
    std::cout << backend << '\n';
    if (ports) {
        U count = natural(argv[3]);
        std::string target = argv[4];
        U n = target.size();
        if (!count || !n || n > width || count-1 > width-n ||
            (width-n-(count-1))%2 || target.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("expected positive count, nonempty binary word and exact cone");
        Row pattern((n+63)/64);
        for (U i = 0; i < n; ++i) pattern[i/64] |= U(target[i]-'0') << (i%64);
        for (U j = (width-n-(count-1))/2;; --j) {
            U port = first_port(row, j, count, target, pattern);
            if (port != count) {
                std::cout << time << ' ' << port << '\n';
                return 0;
            }
            if (!j) break;
            edit();
            update(row.data(), last, width-2*time, 1);
            ++time;
        }
        std::cout << "-1 -1\n";
        return 0;
    }
    if (scan) {
        std::string target = argv[3];
        U n = target.size();
        const U span = temporal ? 1 : n;
        if (n == 0 || n > 64 || span > width || (width-span)%2 ||
                target.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument(rays ? "expected 1 to 64 bits and an exact ray cone" :
                                         "expected 1 to 64 bits and an exact stationary cone");
        U mask = none >> (64-n), wanted = 0;
        for (U i = 0; i < n; ++i) wanted |= U(target[i]-'0') << i;
        if (rays) {
            // The cone's leftmost n cells at tick t begin at site left+t.
            // Report every match, including overlaps and both endpoints.
            for (U through = (width-n)/2;;) {
                if ((row[0] & mask) == wanted) std::cout << time << '\n';
                if (time == through) break;
                edit();
                update(row.data(), last, width-2*time, 1);
                ++time;
            }
            return 0;
        }
        U history = 0;
        for (U j = (width-span)/2;; --j) {
            U field = row[j/64] >> (j%64);
            if (temporal) {
                // The oldest real sample is bit zero once n samples exist.
                history = (history >> 1) | ((field & 1) << (n-1));
                field = history;
            } else if (j%64) {
                field |= row[j/64+1] << (64-j%64);
            }
            if ((!temporal || time+1 >= n) && (field & mask) == wanted) {
                std::cout << time << '\n';
                return 0;
            }
            if (!j) break;
            edit();
            update(row.data(), last, width-2*time, 1);
            ++time;
        }
        std::cout << "-1\n";
        return 0;
    }
    // In wire mode the only extra operation is a literal assignment.
    // A width-zero event takes a fourth number indexing either constant
    // (0 or 1) or a previously sampled bit, numbered from 2. No predicate
    // or data-dependent address is evaluated by this interface.
    std::vector<U> wire{0, 1};
    U t, pos, len;
    while (std::cin >> std::ws && !std::cin.eof()) {
        if (!(std::cin >> t >> pos >> len) || t < time || t > U(-1)/2 ||
            (!suffix && t > width/2))
            throw std::invalid_argument("invalid sample tick");
        U available = suffix ? width : width-2*t;
        if (pos > available || len > available-pos || (suffix && !len))
            throw std::invalid_argument("invalid sample or insufficient cone");
        // All samples at the chosen tick precede the intervention. A flip
        // can activate a new word far beyond the old nonzero suffix.
        while (next < changes.size() && changes[next].tick < t) {
            U tick = changes[next].tick;
            update(row.data(), last, width-2*time, tick-time);
            time = tick;
            edit();
        }
        update(row.data(), last, suffix ? 0 : width-2*time, t-time);
        time = t;
        if (wires && !len) {
            U source;
            if (!(std::cin >> source) || source >= wire.size() || pos >= width-2*time)
                throw std::invalid_argument("invalid wire address");
            U mask = U(1) << (pos%64);
            row[pos/64] = (row[pos/64] & ~mask) | (wire[source] << (pos%64));
            last = std::max(last, pos/64+1);
            continue;
        }
        if (wires)
            for (U j = pos; j < pos+len; ++j)
                wire.push_back((row[j/64] >> (j%64)) & 1);
        for (U j = pos; j < pos+len; ++j)
            std::cout.put(char('0'+((row[j/64] >> (j%64)) & 1)));
        std::cout.put('\n');
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
