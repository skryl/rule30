// Arbitrary-history terminal screen. See BobbinLogicTail{Clock,Escape,Compress}.lean.
// g++ -std=c++17 -O3 -march=native tail_clock.cpp -o /tmp/tail-clock
#include "tail_pulse.hpp"
#include <iostream>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

namespace {
using namespace pulse;
using Paths = std::array<int,8>;
using Cursor = std::array<int,9>;
constexpr int states = 1953125; // 5^9
constexpr const char *unit = "030403";
constexpr const char *routes[8] = {
    "3213002004", "3213034241", "3213034243", "3213034440",
    "3213034444", "4034444132", "4034444133", "4034444444"
};
int previous[5*states], viable[states];
string divider[8];
bool returning=false;

// On an echo the terminal may return up to three extra twos and
// must then agree after one sweep. At every cut the projected
// multiplier and terminal have incomparable prefixes. See Tail.Front.
bool conflict(const string &y, const string &t) {
    if (!returning) return false;
    auto a=image(y), b=image(t);
    return a.compare(0,b.size(),b)==0 || b.compare(0,a.size(),a)==0;
}

string step(int p, const string &w) {
    return translate(image(w),p);
}

int enc(const char *s) {
    int r=0;
    for (; *s; ++s) r=5*r+(*s-'0');
    return r;
}

// Tabulate the inverse effect of one high on a nine-sweep history.
// The cursor at the first sweep is handled separately. Subsequent
// cursors must leave the current growing unit unchanged.
Paths init() {
    Paths start;
    for (int j=0; j<8; ++j) {
        string x;
        for (int i=0; i<5; ++i) x+=unit;
        x=step(3,x);
        for (const char *s=routes[j]; *s; ++s) x=step(*s-'0',x);
        divider[j]=x;
        start[j]=enc(routes[j]+1);
    }
    for (int i=0; i<states; ++i) {
        Cursor h;
        int r=i;
        for (int k=8; k>=0; --k) { h[k]=r%5; r/=5; }
        for (int c=0; c<5; ++c) {
            int next=0;
            string y(1,char('0'+c));
            for (int p : h) {
                next=5*next+(p+shift(y))%5;
                y=step(p,y);
            }
            previous[c*states+next]=i;
            if (i==next && !y.empty() && shift(y)==0)
                viable[i] |= 1<<((c+4)%5);
        }
    }
    return start;
}

// The first five routes start with phase 3, the other three with 4.
// The second head therefore shifts all terminal emissions by one.
// AVX2 updates the eight inverse histories in one gather.
Paths prepend(const Paths &x, int c) {
    Paths y;
    int a=c*states, b=((c+1)%5)*states;
#if defined(__AVX2__)
    auto u=_mm256_loadu_si256(reinterpret_cast<const __m256i *>(x.data()));
    auto v=_mm256_add_epi32(u,_mm256_setr_epi32(a,a,a,a,a,b,b,b));
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(y.data()),
                       _mm256_i32gather_epi32(previous,v,4));
#else
    for (int j=0; j<8; ++j) y[j]=previous[(j<5?a:b)+x[j]];
#endif
    return y;
}

struct Residue {
    int z,o,t,f;
    static int digits(const string &w, char c) {
        return int(std::count(w.begin(),w.end(),c)%5);
    }
    explicit Residue(const string &w):
        z(digits(w,'0')), o(digits(w,'1')), t(digits(w,'2')), f(digits(w,'4')) {}
    bool overlaps(const Residue &b) const {
        return (!(z|b.z) || !(t|b.t) || !(f|b.f));
    }
    bool one() const { return (o+f)%5==0; }
    void tick() {
        int k=z;
        z=t; o=(o+f)%5; t=f; f=k;
    }
};

struct Cut {
    string x, y, t;
    Cut next(int q) const {
        int p=(q+5-shift(t))%5;
        return {step(q,x),step(p,y),step(p,t)};
    }

    bool room(int n) const {
        if (image(x).size()==5) return true;
        if (shift(x) || shift(y)) return false;
        if (!n) return true;
        for (int q=0; q<5; ++q)
            if (next(q).room(n-1)) return true;
        return false;
    }

    // With disjoint zero positions among z,t,f, only phases 1 and 4
    // can keep both units transparent. The profile after the first
    // phase 1 repeats modulo 15 fours, so one representative of each
    // delay suffices. See Clock.Compress.exact.
    bool periodic(int n) const {
        Residue a(x), b(y);
        if (a.overlaps(b)) {
            if (!n) return true;
            for (int q=0; q<5; ++q)
                if (next(q).survives(n-1)) return true;
            return false;
        }
        Cut u=*this;
        int elapsed=0;
        for (int i=0; i<15; ++i) {
            if (a.one() && b.one()) {
                while (elapsed<i) { u=u.next(4); ++elapsed; }
                auto v=u.next(1);
                if (v.room(4) && (n<=0 || v.survives(n-1))) return true;
            }
            a.tick(); b.tick();
        }
        return false;
    }

    bool survives(int n) const {
        if (x==unit) return true;
        if (x.empty() || y.empty() || t.empty() || shift(x) || shift(y) || conflict(y,t))
            return false;
        if (x.size()>6 && x.find('3')==string::npos && y.find('3')==string::npos &&
            t.find('3')==string::npos) return periodic(n);
        if (!n) return true;
        for (int q=0; q<5; ++q)
            if (next(q).survives(n-1)) return true;
        return false;
    }
};

struct Search {
    int extra;
    string rev;
    std::uint64_t probes=0, seeds=0, records=0;

    void verify(int root, const Paths &masks) {
        ++probes;
        string w(rev.rbegin(),rev.rend());
        int d=(8-root)%5;
        string normalized=translate(w,5-root);
        if (returning && (normalized.empty() || normalized.front()=='1')) return;
        std::array<string,8> path, output, pending;
        int arm=0;
        for (int j=0; j<8; ++j) {
            if (j==5 && !arm) return;
            int p=(root+(j>=5))%5;
            if (!(masks[j] & (1<<p))) continue;
            string y(1,char('0'+(p+1)%5));
            string t=translate(normalized,p);
            string h(1,char('0'+p));
            for (const char *s=routes[j]+1; *s; ++s) {
                if (conflict(y,t)) break;
                p=(*s-'0'+5-shift(t))%5;
                h+=char('0'+p);
                y=step(p,y);
                t=step(p,t);
            }
            if (h.size()!=10 || !Cut{divider[j],y,t}.survives(std::min(extra,3))) continue;
            pending[j]=y;
            arm |= j>=5 ? 2 : 1;
            path[j]=h;
            output[j]=t;
        }
        if (arm!=3) return;
        if (extra>3) {
            arm=0;
            for (int j=7; j>=0; --j) {
                if (j==4 && !arm) return;
                if (path[j].empty()) continue;
                if (!Cut{divider[j],pending[j],output[j]}.survives(extra)) {
                    path[j].clear();
                    continue;
                }
                arm |= j>=5 ? 2 : 1;
            }
            if (arm!=3) return;
        }
        ++seeds;
        for (int j=0; j<8; ++j) if (!path[j].empty()) {
            ++records;
            std::cout << j << ' ' << d << ' ' << normalized << ' '
                      << path[j] << ' ' << output[j] << '\n';
        }
    }

    void walk(const Paths &h, int n) {
        Paths masks;
        int a=0,b=0;
        for (int j=0; j<8; ++j) {
            masks[j]=viable[h[j]];
            if (j<5) a|=masks[j]; else b|=masks[j];
        }
        // The second head adds one to the first entering cursor.
        int both=a & ((b>>1)|(b<<4));
        for (; both; both&=both-1) verify(__builtin_ctz(both),masks);
        if (n) for (int c=0; c<5; ++c) {
            rev+=char('0'+c);
            walk(prepend(h,c),n-1);
            rev.pop_back();
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        int mass=argc>1?std::stoi(argv[1]):7, extra=argc>2?std::stoi(argv[2]):4;
        if (mass<0 || mass>26 || extra<0 || extra>32)
            throw std::invalid_argument("expected mass 0..26, extra 0..32");
        if (argc>3) {
            if (argc!=4 || string(argv[3])!="--return")
                throw std::invalid_argument("optional flag is --return");
            returning=true;
        }
        Search search{};
        search.extra=extra;
        search.walk(init(),mass);
        std::cerr << "mass <= " << mass << " extra " << extra << " probes "
                  << search.probes << " seeds " << search.seeds
                  << " records " << search.records << '\n';
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
