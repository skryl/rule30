// Enumerate charged five-to-one register identities of a given mass.
// The original word is recovered from the emitted labels of its five copies.
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;

class Search {
    const int mass, period;
    int shift=0;
    string seed, history;
    std::vector<string> layer;

    static char add(char a, int b) { return char('0'+(a-'0'+b)%5); }

    static void emit(const string &w, string &v) {
        constexpr std::array<const char *,5> highs={"0","2","1","","23"};
        int p=0;
        v.clear();
        for (char d:w) {
            for (auto c=highs[d-'0']; *c; ++c) v+=add(*c,p);
            if (d=='3') p=(p+1)%5;
        }
    }

    // The input word of this layer must leave the clock unchanged
    // unless this is the terminal recovered unit.
    void visit(int h) {
        const string &w=layer[h];
        int delta=0;
        for (char d:w) delta+=(d=='3');
        delta%=5;
        if (delta && delta!=shift) return;
        if (!delta && h==period) return;
        string &v=layer[h+1];
        emit(w,v);
        if (v.empty()) return;
        if (delta) {
            if (v.size()!=seed.size()) return;
            int p=(5+seed[0]-v[0])%5;
            for (size_t i=1; i<v.size(); ++i) if (add(v[i],p)!=seed[i]) return;
            history[0]=char('0'+p);
            std::cout<<history.substr(0,h)<<' '<<w<<' '<<shift<<' '<<seed<<'\n';
            return;
        }
        for (int p=0; p<5; ++p) {
            history[h]=char('0'+p);
            visit(h+1);
            if (p<4) for (char &d:v) d=add(d,1);
        }
    }

    void choose(int i) {
        if (i<mass) {
            for (char d='0'; d<='4'; ++d) {
                seed[i]=d;
                choose(i+1);
            }
            return;
        }
        // All five translates occur in the first generation.
        for (shift=1; shift<5; ++shift) {
            auto &w=layer[1];
            w.clear();
            for (int j=0; j<5; ++j) for (char x:seed) w+=add(x,shift*j);
            visit(1);
        }
    }

public:
    Search(int m, int h) : mass(m), period(h) {
        if (m<1 || m>15 || m%5 || h<1 || h>20)
            throw std::invalid_argument("expected mass 5, 10 or 15 and period 1..20");
        seed.resize(m);
        history.resize(h);
        layer.resize(h+2);
    }

    void run() { choose(0); }
};
}

int main(int argc, char **argv) {
    try {
        if (argc!=3) throw std::invalid_argument("usage: duo-pressure mass max-period");
        Search(std::stoi(argv[1]),std::stoi(argv[2])).run();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
