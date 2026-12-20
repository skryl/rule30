// Shortest one-step predecessors of a specified nine-sweep controller.
// Vertices are phase histories paired with positions in the required output.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::string;

constexpr std::array<const char *,25> trace={
    "041100123","041110123","041120123","141220123","141220220",
    "141220340","101220340","111220340","211230340","221230340",
    "231230340","231330301","231431301","341431301","341031301",
    "341131401","341232001","341333101","441434101","441044111",
    "441100112","441200112","441300112","041400123","041000123"
};
constexpr std::array<int,25> target={0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,3,4,4,4,0,0,0,0,0,0};

int number(const string &w) {
    int n=0;
    for (auto i=w.rbegin(); i!=w.rend(); ++i) n=5*n+(*i-'0');
    return n;
}

struct Edge {
    int next, previous;
    int offset, length;
};

struct Machine {
    int size=1;
    std::vector<std::array<Edge,5>> row;
    string output;

    // Read one letter through a history, least significant digit first.
    // Lifting h sweeps to h+1 adds one initial Bobbin sweep.
    Machine() : row(1), output("01234") {
        for (int x=0; x<5; ++x) row[0][x]={0,0,x,1};
    }

    explicit Machine(const Machine &t, int) : size(5*t.size), row(size) {
        constexpr std::array<const char *,5> highs={"0","2","1","","23"};
        output.reserve(6*size);
        for (int i=0; i<size; ++i) {
            for (int x=0; x<5; ++x) {
                int p=i%5, q=i/5;
                auto &e=row[i][x];
                e.offset=static_cast<int>(output.size());
                for (const char *c=highs[x]; *c; ++c) {
                    const auto &v=t.row[q][(p+*c-'0')%5];
                    output.append(t.output,v.offset,v.length);
                    q=v.next;
                }
                e.length=static_cast<int>(output.size())-e.offset;
                e.next=5*q+(p+(x==3))%5;
                row[e.next][x].previous=i;
            }
        }
    }
};

struct Cut {
    int start, stop;
    string word;
};

class Search {
    struct Side {
        std::vector<int> frontier;
        // A digit marks a traversed edge. Codes 5 through 29 are seeds.
        std::vector<std::int8_t> seen;
    };
    const Machine &t;
    Side side[2];

    int key(int phase, int k) const { return k*t.size+phase; }

    bool mark(int j, int v, int code, std::vector<int> &queue) {
        if (side[j].seen[v]!=-1) return false;
        side[j].seen[v]=static_cast<std::int8_t>(code);
        if (side[1-j].seen[v]!=-1) return true;
        queue.push_back(v);
        return false;
    }

    Cut join(int v) const {
        int i=v;
        string left;
        while (side[0].seen[i]<5) {
            int x=side[0].seen[i];
            int p=t.row[i%t.size][x].previous;
            i=key(p,i/t.size-t.row[p][x].length);
            left+=char('0'+x);
        }
        std::reverse(left.begin(),left.end());
        int stop=(side[0].seen[i]-5)%5;
        i=v;
        while (side[1].seen[i]<5) {
            int x=side[1].seen[i];
            const auto &e=t.row[i%t.size][x];
            i=key(e.next,i/t.size+e.length);
            left+=char('0'+x);
        }
        return {side[1].seen[i]-5,stop,std::move(left)};
    }

public:
    explicit Search(const Machine &m) : t(m) {}

    Cut previous(const Cut &goal) {
        if (goal.word.size()>=std::size_t(std::numeric_limits<int>::max()/t.size))
            throw std::length_error("position and history no longer fit in one index");
        for (auto &s : side) s.seen.assign((goal.word.size()+1)*t.size,-1);
        for (int i=0; i<25; ++i) {
            if (target[i]==goal.stop) {
                int v=key(number(trace[i]),0);
                if (mark(0,v,5+i,side[0].frontier)) return join(v);
            }
            if (target[i]==goal.start%5) {
                int p=number(string(trace[i]+1)+trace[goal.start][0]);
                int v=key(p,static_cast<int>(goal.word.size()));
                if (mark(1,v,5+i,side[1].frontier)) return join(v);
            }
        }

        // Expand one whole breadth-first layer at a time. A meeting
        // gives a shortest predecessor of this particular goal.
        std::vector<int> next;
        while (!side[0].frontier.empty() && !side[1].frontier.empty()) {
            int j=side[1].frontier.size()<side[0].frontier.size();
            next.clear();
            for (int v : side[j].frontier) {
                int p=v%t.size, k=v/t.size;
                for (int x=0; x<5; ++x) {
                    int q=j ? t.row[p][x].previous : p;
                    const auto &e=t.row[q][x];
                    int start=j ? k-e.length : k;
                    if (start<0 || std::size_t(start+e.length)>goal.word.size() ||
                        goal.word.compare(start,e.length,t.output,e.offset,e.length)) continue;
                    int w=j ? key(q,start) : key(e.next,start+e.length);
                    if (mark(j,w,x,next)) return join(w);
                }
            }
            side[j].frontier.swap(next);
        }
        throw std::logic_error("no predecessor");
    }
};
}

int main(int argc, char **argv) {
    if (argc!=2 && argc!=5) {
        std::cerr<<"usage: pressure-nine CALLS [START STOP WORD]\n";
        return 2;
    }
    int n=std::stoi(argv[1]);
    Cut c{0,0,""};
    if (argc==5) c={std::stoi(argv[2]),std::stoi(argv[3]),argv[4]};
    if (n<0 || c.start<0 || c.start>=25 || c.stop<0 || c.stop>=5 ||
        c.word.find_first_not_of("01234")!=string::npos) return 2;

    Machine t;
    for (int h=0; h<9; ++h) t=Machine(t,h);
    for (int i=0; i<n; ++i) {
        c=Search(t).previous(c);
        std::cout<<c.start<<" "<<c.stop<<" "<<c.word<<std::endl;
    }
}
