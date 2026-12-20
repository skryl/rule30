// Joint pulse graph for an empty middle or terminal.
// g++ -std=c++17 -O3 -march=native tail_pulse.cpp -o /tmp/tail-pulse
#include "tail_pulse.hpp"
#include <iostream>

namespace {
using pulse::Light;
using std::string;
using std::vector;

struct Product {
    struct Pair {
        int x,y,d;
        int start=0, end=0;
    };
    struct Edge {
        int target;
        bool pop,push;
    };
    const Light &b, &v;
    vector<Pair> states;
    vector<Edge> edges;
    std::unordered_map<std::uint64_t,int> ids;

    Product(const Light &divider, const Light &multiplier) : b(divider), v(multiplier) {}

    int add(int x,int y,int d) {
        auto rank=(std::uint64_t(x)*v.row.size()+y)*5+d;
        if (states.size()>=std::numeric_limits<int>::max())
            throw std::overflow_error("too many product vertices");
        int i=int(states.size());
        auto pair=ids.emplace(rank,i);
        if (!pair.second) return pair.first->second;
        states.push_back({x,y,d});
        return i;
    }

    void build() {
        // Rotate to one divider anchor. The multiplier need not pass
        // through its anchor on the same sweep.
        for (std::size_t j=0; j<v.row.size(); ++j)
            for (int d=0; d<5; ++d) add(0,int(j),d);
        for (std::size_t i=0; i<states.size(); ++i) {
            Pair current=states[i];
            states[i].start=int(edges.size());
            for (int p=0; p<5; ++p) {
                const auto &a=b.row[current.x].edge[(p+current.d)%5];
                const auto &c=v.row[current.y].edge[p];
                for (auto &u : a) for (auto &w : c) {
                    int target=add(u.y,w.y,(u.shift+5-w.shift)%5);
                    if (edges.size()>=std::numeric_limits<int>::max())
                        throw std::overflow_error("too many product arrows");
                    edges.push_back({target,u.evt,w.evt});
                }
            }
            states[i].end=int(edges.size());
        }
        ids.clear();
    }

    void report() const {
        // Iterative Tarjan SCCs. A common periodic trajectory must
        // have both kinds of edge internal to one component.
        struct Visit { int index=-1, low=-1, component=-1; };
        struct Frame { int i,next; };
        vector<int> active;
        vector<Frame> pending;
        vector<Visit> visit(states.size());
        int seen=0, count=0;
        auto enter=[&](int i) {
            visit[i].index=visit[i].low=seen++;
            pending.push_back({i,states[i].start});
            active.push_back(i);
        };
        for (std::size_t root=0; root<states.size(); ++root) {
            if (visit[root].index!=-1) continue;
            enter(int(root));
            while (!pending.empty()) {
                auto &f=pending.back();
                int x=f.i;
                if (f.next<states[x].end) {
                    int y=edges[f.next++].target;
                    if (visit[y].index<0) enter(y);
                    else if (visit[y].component<0)
                        visit[x].low=std::min(visit[x].low,visit[y].index);
                    continue;
                }
                pending.pop_back();
                if (visit[x].low==visit[x].index) {
                    int y;
                    do {
                        y=active.back();
                        active.pop_back();
                        visit[y].component=count;
                    } while (x!=y);
                    ++count;
                }
                if (!pending.empty()) {
                    auto &parent=visit[pending.back().i];
                    parent.low=std::min(parent.low,visit[x].low);
                }
            }
        }
        vector<int> event(count);
        for (std::size_t i=0; i<states.size(); ++i) {
            int s=visit[i].component;
            for (int k=states[i].start; k<states[i].end; ++k) {
                auto e=edges[k];
                if (visit[e.target].component==s)
                    event[s]|=int(e.pop)+2*int(e.push);
            }
        }
        int pop=0,push=0,both=0;
        for (int mask : event) {
            pop+=(mask&1)!=0;
            push+=(mask&2)!=0;
            both+=mask==3;
        }
        std::cout<<"joint states "<<states.size()<<" transitions "<<edges.size()
                 <<" components "<<count<<" pop "<<pop<<" push "<<push<<" both "<<both<<'\n';
    }
};

string shortest(const Light &v) {
    // Reach a normalized constant word of length five. The last
    // freely chosen cursor translates its next emission to 22222.
    vector<int> previous(v.row.size(),-1), offset(v.row.size()), queue{0};
    vector<char> step(v.row.size());
    previous[0]=0;
    offset[0]=1;  // 2 emits 1 at cursor zero
    for (std::size_t j=0; j<queue.size(); ++j) {
        int i=queue[j];
        if (v.row[i].word=="00000") {
            string path(1,char('0'+(2+5-offset[i])%5));
            for (; i; i=previous[i]) path+=step[i];
            std::reverse(path.begin(),path.end());
            string w="2";
            for (char c : path) {
                if (pulse::shift(w)!=0) throw std::logic_error("lost unit cursor");
                w=pulse::translate(pulse::image(w),c-'0');
            }
            if (w!="22222") throw std::logic_error("lost unit output");
            return path;
        }
        for (int p=0; p<5; ++p) {
            for (auto &a : v.row[i].edge[p]) {
                if (a.evt || previous[a.y]!=-1) continue;
                previous[a.y]=i;
                offset[a.y]=a.shift;
                step[a.y]=char('0'+(p+5-offset[i])%5);
                queue.push_back(a.y);
            }
        }
    }
    return "";
}
} // namespace

int main(int argc,char **argv) {
    try {
        int width=argc>1 ? std::stoi(argv[1]) : 30;
        Light v,b;
        v.load(false,width);
        v.report(std::cout,"multiplier");
        auto path=shortest(v);
        if (!path.empty()) std::cout<<"shortest "<<path.size()<<' '<<path<<'\n';
        b.load(true,width);
        b.report(std::cout,"divider");
        Product g(b,v);
        g.build();
        g.report();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
