// Search for exact returning words of the five-rule source.
// Each graph edge is grown outward from one label which reproduces
// itself at the same position. The expansion limit applies on each side.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::string;

struct Transfer {
    int phase;
    string word;
};

struct Arc {
    int next;
    string word;
};

class Search {
    const int period, limit;
    int size=1;
    std::vector<std::vector<Arc>> edges;
    std::vector<int> seen;
    int epoch=0;
    struct Node {
        int state, parent;
        const Arc *via;
    };
    std::vector<Node> todo;

    static Transfer sweep(int p, const string &w) {
        constexpr std::array<const char *,5> highs={"0","2","1","","23"};
        string z;
        for (char d:w) {
            for (auto c=highs[d-'0']; *c; ++c) z+=char('0'+(p+*c-'0')%5);
            if (d=='3') p=(p+1)%5;
        }
        return {p,std::move(z)};
    }

    // For reverse traversal we know the output phase on each sweep.
    // The number of threes fixes its input phase. Labels evolve forward.
    Transfer apply(int p, string w, bool reverse=false) const {
        int out=0;
        for (int i=1; i<size; i*=5) {
            int q=p%5;
            if (reverse) q=(q+5-std::count(w.begin(),w.end(),'3')%5)%5;
            auto x=sweep(q,w);
            out+=i*(reverse ? q : x.phase);
            w=std::move(x.word);
            p/=5;
        }
        return {out,std::move(w)};
    }

    int clock(string w) const {
        int p=4, s=0;
        for (int i=1; i<size; i*=5) {
            s+=i*p;
            auto x=sweep(p,w);
            p=x.phase;
            w=std::move(x.word);
        }
        return s;
    }

    bool extend(int &p, string &w, bool left) const {
        if (left) std::reverse(w.begin(),w.end());
        for (size_t i=0; i<w.size(); ++i) {
            if (w.size()>size_t(limit)) return false;
            auto x=apply(p,string(1,w[i]),left);
            if (left) std::reverse(x.word.begin(),x.word.end());
            w+=x.word;
            p=x.phase;
        }
        if (left) std::reverse(w.begin(),w.end());
        return true;
    }

    // Recover one nonempty path, minimizing number of arcs.
    string path(int start, int goal, char first=0) {
        ++epoch;
        todo.clear();
        todo.push_back({start,-1,nullptr});
        for (size_t i=0; i<todo.size(); ++i) {
            for (const Arc &e:edges[todo[i].state]) {
                if (!i && first && e.word[0]!=first) continue;
                if (e.next==goal) {
                    string w=e.word;
                    for (int j=int(i); j; j=todo[j].parent) w=todo[j].via->word+w;
                    return w;
                }
                if (seen[e.next]==epoch) continue;
                seen[e.next]=epoch;
                todo.push_back({e.next,int(i),&e});
            }
        }
        return {};
    }

    string digits(int p) const {
        string s;
        for (int i=0; i<period; ++i,p/=5) s+=char('0'+p%5);
        return s;
    }

public:
    Search(int h, int bound) : period(h), limit(bound) {
        if (h<1 || h>9 || bound<0) throw std::invalid_argument("expected 1..9 sweeps and nonnegative limit");
        for (int i=0; i<h; ++i) size*=5;
        edges.resize(size);
        seen.resize(size);
    }

    void build() {
        for (int p=0; p<size; ++p) {
            for (char d='0'; d<='4'; ++d) {
                auto x=apply(p,string(1,d));
                for (size_t k=0; k<x.word.size(); ++k) {
                    if (x.word[k]!=d) continue;
                    int a=p, b=x.phase;
                    string left=x.word.substr(0,k), right=x.word.substr(k+1);
                    if (extend(a,left,true) && extend(b,right,false))
                        edges[a].push_back({b,left+d+right});
                }
            }
        }
    }

    void solve() {
        size_t best=string::npos;
        std::vector<string> results;
        for (int s=4; s<size; s+=5) {
            int t=s/5+4*(size/5);
            string w=path(s,t,'2');
            if (w.empty()) continue;
            // Try anchored cuts where both pieces already return exactly.
            int p=s;
            size_t depth=0;
            for (size_t i=1; i<=w.size(); ++i) {
                auto x=apply(p,w.substr(i-1,1));
                p=x.phase;
                depth+=x.word.size();
                if (depth!=i) continue;
                string loop=path(p,p);
                if (loop.empty()) continue;
                string left=w.substr(0,i), right=w.substr(i);
                for (int d=1; d<5; ++d) {
                    int high=clock(left+string(d,'3')+right);
                    auto a=apply(high,left);
                    if (a.word.empty() || a.word[0]!='1') continue;
                    int q=a.phase, n=0;
                    do {
                        q=apply(q,loop).phase;
                        ++n;
                    } while (q!=a.phase && n*loop.size()<best);
                    if (q==a.phase && n*loop.size()<=best) {
                        if (n*loop.size()<best) results.clear();
                        best=n*loop.size();
                        results.push_back(digits(s)+" "+digits(high)+" "+left+" "+loop+" "+
                               std::to_string(n)+" "+string(d,'3')+" "+right);
                    }
                }
            }
        }
        if (results.empty()) results.push_back("none");
        for (const string &row:results) std::cout<<row<<'\n';
    }
};
}

int main(int argc, char **argv) {
    try {
        if (argc!=3) throw std::invalid_argument("usage: duo-arcs period limit");
        Search search(std::stoi(argv[1]),std::stoi(argv[2]));
        search.build();
        search.solve();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
