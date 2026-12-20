#ifndef RULE30_BOBBIN_TAIL_LANE_HPP
#define RULE30_BOBBIN_TAIL_LANE_HPP

// Input schedules and source sweeps for the controller searches.
// The Lean counterparts are Renew.Graph.arm and Renew.Graph.shortArm.
#include <array>
#include <stdexcept>
#include <string>

namespace lane {
using std::string;

struct Path {
    int first;
    string before, after;

    explicit Path(const string &s) {
        auto k = s.find('_');
        if (k == string::npos || k == 0 || s.find('_', k + 1) != string::npos ||
            s.find_first_not_of("01234_") != string::npos)
            throw std::invalid_argument("use digits 0 through 4 with one internal underscore");
        first = s[0] - '0';
        before = s.substr(1, k - 1);
        // One final sweep compares the ordinary normalized high words.
        after = s.substr(k + 1) + "0";
    }
};

// The two arms may wait different numbers of 00 pairs at the underscore.
inline std::array<Path, 2> paths(const string &name) {
    if (name == "base25")
        return {Path("02401441402211124444110311200204441113141044_1"),
                Path("33441202002200104124432321200204441113141044_1")};
    if (name == "230022")
        return {Path("42430241121144444444444441134441044411_040"),
                Path("034110300414143144444104444411_1444100")};
    throw std::invalid_argument("unknown family");
}

inline char high(int p, int c) {
    return char('0' + (p + (c == 0 ? 0 : c == 2 ? 1 : 2)) % 5);
}

// Stream one additional normalized symbol down all pre-wait sweeps.
// The array of cursors records the state at the end of the current prefix.
struct Stack {
    string cursors, data;
    explicit Stack(const Path &p) : cursors(p.before) {}

    void extend(std::size_t i, int c) {
        if (i == cursors.size()) {
            data += char('0' + c);
            return;
        }
        auto &p = cursors[i];
        if (c == 3) {
            p = p == '4' ? '0' : char(p + 1);
            return;
        }
        extend(i + 1, high(p - '0', c) - '0');
        if (c == 4) extend(i + 1, (p - '0' + 3) % 5);
    }
};

inline void sweep(string &dest, const string &src, int p) {
    dest.clear();
    for (char c : src) {
        if (c == '3') p = (p + 1) % 5;
        else {
            dest += high(p, c - '0');
            if (c == '4') dest += char('0' + (p + 3) % 5);
        }
    }
}

} // namespace lane

#endif
