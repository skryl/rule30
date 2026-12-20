// Synchronized divider, middle and multiplier with between-call deposits.
// Build with g++ -O3 -march=native -std=c++17 fold_prism.cpp -o /tmp/prism
// Usage: /tmp/prism 30 7
#include "tail_pulse.hpp"
#include <iostream>
#include <unordered_set>

namespace {
using std::string;
using std::vector;
using Key=std::uint64_t;

int indexOf(std::size_t n) {
    if (n>=std::numeric_limits<int>::max()) throw std::overflow_error("graph too large");
    return int(n);
}

// Vertices are middle profiles with a common shift subtracted. A transition
// chooses the leading digit of the next row. At a boundary we can retain a
// prefix of the result and let the remaining suffix supply new passive units.
struct Middle {
    struct Output {
        int full=-1, lead=0, delta=0;
        string row;
        vector<int> prefix;
    };
    vector<std::array<Output,5>> edges;

    explicit Middle(int bound) {
        if (bound<1 || bound>9) throw std::invalid_argument("middle bound must be 1..9");
        vector<string> words;
        std::unordered_map<string,int> ids;
        for (int k=1,n=1; k<=bound; ++k,n*=5) {
            for (int i=0; i<n; ++i) {
                string w="0";
                for (int j=1,r=i; j<k; ++j,r/=5) w+=char('0'+r%5);
                ids.emplace(w,indexOf(words.size()));
                words.push_back(w);
            }
        }
        edges.resize(words.size());
        for (std::size_t i=0; i<words.size(); ++i) for (int c=0; c<5; ++c) {
            auto &o=edges[i][c];
            string w=pulse::translate(words[i],c);
            o.row=pulse::image(w);
            if (o.row.empty()) continue;
            o.lead=o.row.front()-'0';
            o.delta=pulse::shift(w);
            auto norm=pulse::translate(o.row,5-o.lead);
            for (int j=1; j<=std::min(bound,int(norm.size())); ++j)
                o.prefix.push_back(ids.at(norm.substr(0,j)));
            if (int(norm.size())<=bound) o.full=o.prefix.back();
        }
    }
};

// Fold.Prism.finish. The low deposit must be 0..4 copies of the new
// passive profile translated by the new middle's cursor shift.
bool deposit(const Middle::Output &o, int cut, const string &unit, int lead) {
    int extra=int(o.row.size())-cut;
    if (extra%unit.size() || extra>4*int(unit.size())) return false;
    for (int i=0; i<extra; ++i) {
        int d=(unit[i%unit.size()]-'0'+lead+o.delta)%5;
        if (o.row[cut+i]!='0'+d) return false;
    }
    return true;
}

struct Arrow {
    int target;
    unsigned char c;
    bool boundary;
};

// One projection carries the middle and either the active or passive
// population. The two population anchors may occur at different times.
struct PairGraph {
    struct Node {
        int unit, middle, offset;
        int start=0, end=0, component=-1;
    };
    vector<Node> nodes;
    vector<Arrow> edges;
    vector<bool> live;
    const Middle &m;
    const pulse::Light &unit;
    std::unordered_map<Key,int> ids;

    int get(int u,int k,int d) {
        Key key=(Key(u)*m.edges.size()+k)*5+d;
        int t=indexOf(nodes.size());
        auto r=ids.emplace(key,t);
        if (!r.second) return r.first->second;
        nodes.push_back({u,k,d});
        return t;
    }

    PairGraph(const Middle &middle, const pulse::Light &g, bool passive)
        : m(middle), unit(g) {
        // Take all offsets and every nonempty normalized middle at a
        // singleton unit. Component selection imposes no time bound.
        for (int k=0; k<int(m.edges.size()); ++k)
            for (int d=0; d<5; ++d) get(0,k,d);
        for (std::size_t i=0; i<nodes.size(); ++i) {
            Node s=nodes[i];
            nodes[i].start=indexOf(edges.size());
            for (unsigned char c=0; c<5; ++c) {
                const auto &o=m.edges[s.middle][c];
                if (o.row.empty()) continue;
                for (auto a: unit.row[s.unit].edge[(s.offset+c)%5]) {
                    // The passive offset includes the middle's cursor
                    // displacement. See Fold.Prism.relative.
                    int d=(5+a.shift-o.lead+(passive ? o.delta : 0))%5;
                    // The multiplier produces five copies at the end of
                    // the call. The divider starts the next call with a
                    // nonzero displacement, so mark the arc entering it.
                    bool mark=passive ? a.evt : unit.row[a.y].d!=0;
                    if (!mark) {
                        if (o.full>=0) edges.push_back({get(a.y,o.full,d),c,false});
                    } else {
                        for (int k=0; k<int(o.prefix.size()); ++k) {
                            if (passive && !deposit(o,k+1,unit.row[a.y].word,a.shift)) continue;
                            edges.push_back({get(a.y,o.prefix[k],d),c,true});
                        }
                    }
                }
            }
            nodes[i].end=indexOf(edges.size());
        }
        ids.clear();
        components();
    }

    void components() {
        // Iterative Tarjan traversal. A projected cycle that crosses a
        // boundary must be wholly contained in a component with a mark.
        struct Visit {int number=-1, low=-1;};
        struct Frame {int i, next;};
        vector<Visit> visits(nodes.size());
        vector<Frame> todo;
        vector<int> stack;
        int clock=0;
        auto enter=[&](int i) {
            visits[i].number=visits[i].low=clock++;
            stack.push_back(i);
            todo.push_back({i,nodes[i].start});
        };
        for (int root=0; root<int(nodes.size()); ++root) {
            if (visits[root].number>=0) continue;
            enter(root);
            while (!todo.empty()) {
                auto &frame=todo.back();
                int i=frame.i;
                if (frame.next<nodes[i].end) {
                    int j=edges[frame.next++].target;
                    if (visits[j].number<0) enter(j);
                    else if (nodes[j].component<0)
                        visits[i].low=std::min(visits[i].low,visits[j].number);
                    continue;
                }
                todo.pop_back();
                if (visits[i].number==visits[i].low) {
                    int j;
                    do {
                        j=stack.back();
                        stack.pop_back();
                        nodes[j].component=indexOf(live.size());
                    } while (j!=i);
                    live.push_back(false);
                }
                if (!todo.empty()) {
                    int j=todo.back().i;
                    visits[j].low=std::min(visits[j].low,visits[i].low);
                }
            }
        }
        for (const auto &s:nodes) for (int j=s.start; j<s.end; ++j) {
            const auto &e=edges[j];
            if (e.boundary && nodes[e.target].component==s.component)
                live[s.component]=true;
        }
    }
};

struct Side {
    struct Row {int middle; vector<Arrow> in,out;};
    struct Mark {int a,b; unsigned char c;};
    vector<Row> graph;
    vector<Mark> marks;

    Side(const Middle &m, const pulse::Light &g, bool passive) {
        PairGraph p(m,g,passive);
        vector<int> ids(p.nodes.size(),-1);
        for (int i=0; i<int(ids.size()); ++i) {
            const auto &s=p.nodes[i];
            if (!p.live[s.component]) continue;
            ids[i]=indexOf(graph.size());
            graph.push_back({s.middle,{},{}});
        }
        for (int i=0; i<int(ids.size()); ++i) {
            int a=ids[i];
            if (a<0) continue;
            const auto &s=p.nodes[i];
            for (int j=s.start; j<s.end; ++j) {
                auto e=p.edges[j];
                if (p.nodes[e.target].component!=s.component) continue;
                int b=ids[e.target];
                graph[a].out.push_back({b,e.c,e.boundary});
                graph[b].in.push_back({a,e.c,e.boundary});
                if (e.boundary) marks.push_back({a,b,e.c});
            }
        }
        std::cout<<(passive?"passive":"active")<<" states "<<p.nodes.size()
                 <<" live "<<graph.size()<<" boundaries "<<marks.size()<<'\n';
    }

    Key signature(Mark e) const {
        return (Key(graph[e.a].middle)<<32) | (Key(graph[e.b].middle)<<3) | e.c;
    }

    const vector<Arrow> &edges(int i,bool backwards) const {
        return backwards ? graph[i].in : graph[i].out;
    }
};

Key pack(int i,int j) {return (Key(i)<<32)|unsigned(j);}

struct Join {
    const Side &a,&b;
    std::unordered_set<Key> starts,ends;

    Join(const Side &x, const Side &y) : a(x),b(y) {}

    // Only an early rejection test. Every cycle has arbitrarily long
    // matching extensions on both sides, even if it is a short cycle.
    bool extends(int i,int j,bool left,int count) const {
        if (!count) return true;
        for (auto e:a.edges(i,left)) for (auto f:b.edges(j,left)) {
            if (e.c!=f.c || e.boundary!=f.boundary ||
                a.graph[e.target].middle!=b.graph[f.target].middle) continue;
            if (extends(e.target,f.target,left,count-1)) return true;
        }
        return false;
    }

    void boundaries() {
        std::unordered_map<Key,vector<Side::Mark>> table;
        for (auto m:a.marks) table[a.signature(m)].push_back(m);
        Key paired=0, forward=0, both=0;
        for (auto e:b.marks) {
            auto it=table.find(b.signature(e));
            if (it==table.end()) continue;
            for (auto f:it->second) {
                ++paired;
                if (!extends(f.b,e.b,false,16)) continue;
                ++forward;
                if (!extends(f.a,e.a,true,16)) continue;
                ++both;
                starts.insert(pack(f.b,e.b));
                ends.insert(pack(f.a,e.a));
            }
        }
        std::cout<<"paired "<<paired<<" forward "<<forward<<" both "<<both<<'\n';
    }

    // Can any surviving boundary reach any other (including itself)
    // through unmarked edges? If not, no joint cycle can have a boundary.
    bool meet() {
        vector<Key> front(starts.begin(),starts.end()), back(ends.begin(),ends.end());
        for (auto key:front) if (ends.count(key)) return true;
        std::size_t l=0,r=0;
        while (l<front.size() && r<back.size()) {
            bool left=front.size()-l>back.size()-r;
            auto &queue=left?back:front;
            auto &here=left?ends:starts, &other=left?starts:ends;
            Key z=queue[left?r++:l++];
            int i=int(z>>32),j=int(std::uint32_t(z));
            for (auto e:a.edges(i,left)) for (auto f:b.edges(j,left)) {
                if (e.boundary || f.boundary || e.c!=f.c) continue;
                if (a.graph[e.target].middle!=b.graph[f.target].middle) continue;
                Key key=pack(e.target,f.target);
                if (other.count(key)) return true;
                if (here.insert(key).second) queue.push_back(key);
            }
        }
        return false;
    }
};
} // namespace

int main(int argc, char **argv) try {
    bool control=argc==4 && string(argv[3])=="--control";
    if (argc!=3 && !control)
        throw std::invalid_argument("usage: fold_prism pulse_width middle_width [--control]");
    int width=std::stoi(argv[1]);
    Middle m(std::stoi(argv[2]));
    pulse::Light g;
    g.load(true,width);
    Side a(m,g,false);
    if (control) {
        // Deliberately intersect one projection with itself. Any of its
        // marked components gives a positive check of the join machinery.
        Join j(a,a);
        j.boundaries();
        std::cout<<"self intersection "<<j.meet()<<'\n';
    } else {
        g.load(false,width);
        Side b(m,g,true);
        Join j(a,b);
        j.boundaries();
        bool reached=j.meet();
        std::cout<<"possible connection "<<reached<<'\n';
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
