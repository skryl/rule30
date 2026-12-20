// Self-sustaining division histories. The delta between two inlet pairs
// is proved for arbitrary controllers in BobbinLogicReturnPressure.lean.
#include "tail_pulse.hpp"
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>

namespace {
using std::string;
using Marks = std::set<int>;
using Graph = std::map<string, std::map<int, std::set<string>>>;

string normalized(const string &w) {
    return pulse::translate(w, 5-(w.front()-'0'));
}

// The first two sweeps are fixed. Complete each division with arbitrary
// later phases. A neutral row's absolute translation is immaterial since
// every entering phase is allowed. Breadth first order means the first
// visit to each such row leaves the greatest remaining time.
std::set<string> complete(const string &second, int limit, std::size_t width) {
    std::unordered_set<string> seen;
    std::set<string> ends;
    std::vector<string> layer{second}, next;
    for (int t=2; t<=limit && !layer.empty(); ++t) {
        for (const auto &u : layer) {
            int q=pulse::shift(u);
            string w=pulse::image(u);
            if (w.empty() || w.size()>width) continue;
            if (q) {
                if (w.size()==5) ends.insert(char('0'+q)+normalized(w));
                continue;
            }
            if (t==limit) continue;
            string a=normalized(w);
            if (!seen.insert(a).second) continue;
            for (int p=0; p<5; ++p) next.push_back(pulse::translate(a,p));
        }
        layer.clear();
        layer.swap(next);
    }
    return ends;
}

Graph build(int limit, std::size_t width) {
    Graph result;
    for (int i=0; i<625; ++i) {
        string z="0";
        for (int k=0, j=i; k<4; ++k, j/=5) z+=char('0'+j%5);
        for (int q=1; q<5; ++q) {
            string label=char('0'+q)+z;
            string first;
            for (int j=0; j<5; ++j) first+=pulse::translate(z,q*j);
            for (int p=0; p<5; ++p) {
                string row=pulse::translate(first,p);
                if (pulse::shift(row)) throw std::logic_error("five-copy shift");
                string w=pulse::image(row);
                if (w.empty() || w.size()>width) continue;
                for (int y=0; y<5; ++y) {
                    auto v=complete(pulse::translate(w,y),limit,width);
                    if (!v.empty()) result[label][5*p+y]=std::move(v);
                }
            }
        }
    }
    return result;
}

Graph prune(const Graph &g) {
    Graph next;
    for (const auto &[s, outs] : g)
        for (const auto &[m, ends] : outs)
            for (const auto &t : ends)
                if (g.count(t)) next[s][m].insert(t);
    return next;
}

int more(const string &s, int m) {
    int q=s.front()-'0', p=m/5, y=m%5;
    int drift=pulse::shift(pulse::translate(s.substr(1),p));
    return 5*((p+q)%5) + (y+q+drift)%5;
}

void report(const Graph &g) {
    std::map<int,int> histogram;
    for (const auto &[s, outs] : g) {
        int capacity=0;
        Marks gaps;
        for (const auto &entry : outs) {
            int m=entry.first, n=m, hits=1;
            for (int k=1; k<=4; ++k) {
                n=more(s,n);
                if (outs.count(n)) {
                    gaps.insert(k);
                    ++hits;
                }
            }
            if (more(s,n)!=m) throw std::logic_error("mark period");
            capacity=std::max(capacity,hits);
        }
        ++histogram[capacity];
        if (capacity<2) continue;
        std::cout<<"branch "<<s<<" gaps ";
        for (int k : gaps) std::cout<<k;
        std::cout<<" marks";
        for (const auto &entry : outs) std::cout<<" "<<entry.first/5<<entry.first%5;
        std::cout<<"\n";
    }
    for (const auto &[n, count] : histogram)
        std::cout<<"capacity "<<n<<" profiles "<<count<<"\n";
}
}

int main(int argc, char **argv) {
    if (argc!=3) {
        std::cerr<<"usage: pressure SWEEPS MAX_MASS\n";
        return 2;
    }
    int limit=std::stoi(argv[1]), width=std::stoi(argv[2]);
    if (limit<2 || width<25) return 2;
    auto g=build(limit,width);
    for (int n=1;; ++n) {
        std::size_t edges=0;
        for (const auto &[s, outs] : g)
            for (const auto &entry : outs) edges+=entry.second.size();
        std::cout<<"divisions "<<n<<" profiles "<<g.size()<<" edges "<<edges<<"\n";
        auto next=prune(g);
        if (next==g) break;
        g.swap(next);
    }
    report(g);
}
