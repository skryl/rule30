// Screen 50-pulse words on the four register states with two suffixes.
// A 64-bit lane is a truncated experiment. Rule30/DuetPulseCheck.lean
// independently certifies the selected keys for arbitrary continuations.
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using U = std::uint64_t;
using V = U __attribute__((vector_size(64)));
constexpr U mask = (U(1)<<42)-1;
constexpr U words[] = {0x480073757, 0x2b3397c353f, 0xfc80073757, 0x39b397c353f};

inline V step(V x, unsigned c) {
    return ((x<<1) ^ (x | (x>>1))) ^ U(c);
}
inline V cross(V x) {
    x = (x<<12) | U(1992);
    for (int j=0; j<10; ++j) x = step(step(step(x,0),1),1);
    return x;
}
V initialized() {
    V x;
    for (int i=0; i<8; ++i) {
        const U extra = i>=4 ? 9590129+i*198324 : 0;
        x[i] = words[i%4] | (extra<<42);
    }
    for (int i=0; i<4; ++i) x = cross(x);
    return x;
}
inline bool admissible(V x, int value) {
    return ((x[0]|x[1]|x[2]|x[3]|x[4]|x[5]|x[6]|x[7])&1)==0 || value;
}
int decode(U x) {
    for (int i=0; i<4; ++i) if ((x&mask)==words[i]) return i;
    return -1;
}
U candidates=0, screened=0, emitted=0;
int evaluate(V x) {
    ++candidates;
    if ((x[0]&x[1]&x[2]&x[3]&x[4]&x[5]&x[6]&x[7]&1)==0) return -1;
    ++screened;
    for (int j=0; j<7; ++j) x = cross(x);
    const V y = x&mask;
    const auto good = (y==words[0])|(y==words[1])|(y==words[2])|(y==words[3]);
    if (!(good[0] && good[1] && good[2] && good[3])) return -1;
    int code=0;
    for (int i=0; i<4; ++i) {
        if (y[i]!=y[i+4]) return -1;
        code |= decode(y[i])<<(i*2);
    }
    return code;
}
void show(U pulses, int f) {
    ++emitted;
    std::cout << pulses << " ";
    for (int i=0; i<4; ++i) std::cout << ((f>>(2*i))&3);
    std::cout << '\n';
}
bool seen[256];
void search(V x, int n, U code) {
    if (n==50) {
        const int f = evaluate(x);
        if (f<0 || seen[f]) return;
        int states=0;
        for (int j=0; j<4; ++j) states |= 1<<((f>>(2*j))&3);
        if (std::popcount(unsigned(states))<3) return;
        seen[f] = true;
        show(code,f);
        return;
    }
    const V y = step(x,0);
    if (admissible(x,0)) search(y,n+1,code);
    search(y^U(1),n+1,code|(U(1)<<n));
}

int probe(U pulses) {
    V x = initialized();
    for (int n=0; n<50; ++n) {
        const int v = (pulses>>n)&1;
        if (!admissible(x,v)) return -1;
        x = step(x,v);
    }
    return evaluate(x);
}
} // namespace

int main(int argc, char **argv) {
    if (argc==2 && std::string_view(argv[1])=="--search") {
        search(initialized(),0,0);
        std::cerr << candidates << " words, " << screened << " final crossings, "
                  << emitted << " distinct candidate maps of rank at least three\n";
        return 0;
    }
    if (argc==1) {
        std::cerr << "usage: duet_search --search | DECIMAL_PULSES ...\n";
        return 2;
    }
    for (int i=1; i<argc; ++i) {
        const std::string_view s(argv[i]);
        U pulses = 0;
        const auto [p,ec] = std::from_chars(s.data(),s.data()+s.size(),pulses);
        if (ec!=std::errc{} || p!=s.data()+s.size() || pulses>=(U(1)<<50)) {
            std::cerr << "expected unsigned 50-bit pulse word\n";
            return 2;
        }
        const int f = probe(pulses);
        if (f<0) {
            std::cerr << "no matching four-state action for " << pulses << "\n";
            return 1;
        }
        show(pulses,f);
    }
}
