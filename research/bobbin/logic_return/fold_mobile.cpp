// Allow arbitrary continuations from the middle word. Test only whether
// a fixed storage unit can perform a fivefold push on both data paths.
// Usage: fold_mobile M Z <tail_family.txt   (Z=1 for the original unit 2)
#include "fold_table.hpp"

namespace {
struct PairState {
    int front, back;

    int advance(int d) const {
        const Table &t=tables[depth];
        const Entry &e=t.entries[front][d];
        int y=back;
        for (unsigned i=e.start; i<e.start+e.len; ++i)
            y=t.entries[y][t.out[i]-'0'].next;
        return y;
    }

    PairState step(int d) const {
        return {tables[depth].entries[front][d].next,advance(d)};
    }
};

int encode(const string &s, int pos) {
    int n=0;
    for (int j=depth-1; j>=0; --j) n=5*n+(s[pos+j]-'0');
    return n;
}

struct Test {
    int limit;
    string z, key;
    Paths x;
    int lead[2]{};
    // The mask for a history prefix records which of the five shifts
    // preserve every phase through this prefix and leave live descendants.
    std::array<std::vector<unsigned>,5> masks;
    std::array<std::vector<string>,5> pending;
    char word[maxLength]{};
    std::uint64_t prefixes=0, six=0, twelve=0, hits=0, jobs=0;

    Test(int m, const string &unit):limit(m),z(unit) {
        if (m<0 || m>maxLength || z.empty() || z.size()>maxLength ||
            z.find_first_not_of("01234")!=string::npos)
            throw std::invalid_argument("expected mass 0..20 and 1..20 residues");
        const auto &tab=tables[depth];
        for (int q=0; q<5; ++q) {
            masks[q].resize(tab.entries.size());
            pending[q].resize(tab.entries.size());
        }
        for (unsigned i=0; i<tab.entries.size(); ++i) {
            for (int p=0; p<5; ++p) {
                auto [s,r]=drive(tab.show(i),shift(p,z));
                if (s!=tab.show(i) || r.empty()) continue;
                pending[p][i]=r;
                for (int a=0; a<5; ++a)
                    masks[a][i]|=1u<<((p+5-a)%5);
            }
        }
    }
    bool second(PairState h, int p) const {
        const Table &t=tables[depth];
        int j=h.back;
        bool live=false;
        for (char c: pending[p][h.front]) {
            const Entry &e=t.entries[j][c-'0'];
            j=e.next;
            live |= e.len>0;
        }
        return live && j==h.back;
    }
    bool check(int b, const string &w, int q) const {
        auto [t,v]=drive(x[b].substr(1),shift(lead[b],w));
        string k=t+'0';
        return drive(k,shift((lead[b]+q)%5,z))==std::make_pair(k,repeat(z,5));
    }

    void test(int n, PairState a, PairState b, unsigned possible) {
        ++six;
        for (; possible; possible&=possible-1) {
            int q=__builtin_ctz(possible);
            if (!second(a,(lead[0]+q)%5) || !second(b,(lead[1]+q)%5)) continue;
            ++twelve;
            string w(word,n);
            if (check(0,w,q) && check(1,w,q)) {
                ++hits;
                std::cout<<"hit "<<key<<" "<<q<<" "<<(n?w:"-")<<"\n";
            }
        }
    }

    void walk(int n, PairState a, PairState b) {
        ++prefixes;
        unsigned possible=masks[lead[0]][a.front]&masks[lead[1]][b.front];
        if (possible) test(n,a,b,possible);
        // Extending the middle *changes* the passive paths. Even if no
        // shift worked here all five longer prefixes must still be tried.
        if (n==limit) return;
        for (int i=0; i<5; ++i) {
            word[n]=char('0'+i);
            walk(n+1,a.step((lead[0]+i)%5),b.step((lead[1]+i)%5));
        }
    }

    void run() {
        PairState s[2];
        for (int b=0; b<2; ++b) {
            if (x[b].size()<1+2*depth || x[b].size()>depth*maxGroups ||
                x[b].find_first_not_of("01234")!=string::npos)
                throw std::invalid_argument("expected 13..120 phases");
            lead[b]=x[b][0]-'0';
            s[b]={encode(x[b],1),encode(x[b],1+depth)};
        }
        ++jobs;
        walk(0,s[0],s[1]);
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc!=3) throw std::invalid_argument("usage: fold_mobile M Z <tail_family.txt");
    for (int i=1; i<=depth; ++i) tables[i].build(tables[i-1]);
    Test t(std::stoi(argv[1]),argv[2]);
    string a,b,c,d,e,f;
    while (std::cin>>t.key) {
        if (!(std::cin>>t.x[0]>>t.x[1]>>a>>b>>c>>d>>e>>f))
            throw std::invalid_argument("expected nine columns per family");
        t.run();
    }
    std::cout<<"families "<<t.jobs<<" prefixes "<<t.prefixes<<" six "<<t.six
             <<" twelve "<<t.twelve<<" hits "<<t.hits<<"\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
