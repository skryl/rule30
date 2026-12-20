#ifndef RULE30_BOBBIN_TAIL_PULSE_HPP
#define RULE30_BOBBIN_TAIL_PULSE_HPP

// Graph of one periodic unit under the five-rule sweep. Its outgoing
// high residues, up to a common translation, and its cursor shift
// determine all next states. See BobbinLogicTailPulse.lean.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace pulse {
using std::string;

inline string translate(string w, int p) {
    for (char &c : w) c=char('0'+(c-'0'+p)%5);
    return w;
}

inline int shift(const string &w) {
    return int(std::count(w.begin(),w.end(),'3')%5);
}

inline string image(const string &w) {
    string out;
    out.reserve(w.size()+1);
    int p=0;
    for (char c : w) {
        if (c=='3') {
            p=(p+1)%5;
        } else {
            int d=c=='0' ? 0 : c=='2' ? 1 : 2;
            out+=char('0'+(p+d)%5);
            if (c=='4') out+=char('0'+(p+3)%5);
        }
    }
    return out;
}

inline bool fifth(const string &s) {
    if (s.empty() || s.size()%5) return false;
    auto n=s.size()/5;
    return std::equal(s.begin()+n,s.end(),s.begin());
}

struct Arc {
    int y;
    unsigned char shift;
    bool evt;
};

struct Thin {
    std::array<std::vector<Arc>,5> edge;
    string word;
    int d;
};

// Outgoing arcs are consecutive in the pool. Incoming arcs form a
// linked list for computing the minimum cost of reaching the start.
struct Builder {
    struct Full {
        string key;
        int start=0, end=0, first=-1;
    };
    struct Link {
        int from, to, prev;
        unsigned char p, displacement;
        bool event;
    };
    bool divider;
    std::size_t width;
    std::vector<Full> nodes;
    std::vector<Link> links;
    std::unordered_map<string,int> ids;

    explicit Builder(bool divide, int limit) : divider(divide), width(limit) {
        if (limit<1) throw std::invalid_argument("a unit needs positive mass");
        add("0",0);
    }

    int add(string w, int d) {
        w+=char('0'+d);
        if (nodes.size()>=std::numeric_limits<int>::max())
            throw std::overflow_error("too many pulse vertices");
        int k=int(nodes.size());
        auto pair=ids.emplace(w,k);
        if (!pair.second) return pair.first->second;
        nodes.push_back({std::move(w)});
        return k;
    }

    void arc(int i, int p, const string &s, int d, bool event) {
        if (s.empty() || s.size()>width) return;
        int q=s.front()-'0';
        int j=add(translate(s,5-q),d);
        if (links.size()>=std::numeric_limits<int>::max())
            throw std::overflow_error("too many pulse transitions");
        int k=int(links.size());
        links.push_back({i,j,nodes[j].first,(unsigned char)p,(unsigned char)q,event});
        nodes[j].first=k;
    }

    void expand(int i) {
        string v=nodes[i].key;
        int d=v.back()-'0';
        v.pop_back();
        if (d) {
            // A divider starts with five copies at a changing cursor.
            // After this first step it follows one ordinary pulse.
            string unit=v;
            for (int j=1; j<5; ++j) v+=translate(unit,d*j);
        }
        nodes[i].start=int(links.size());
        for (int p=0; p<5; ++p) {
            string row=translate(v,p);
            int r=shift(row);
            if (r && !divider) continue;
            string w=image(row);
            if (w.empty()) continue;
            // A nonzero displacement requires a fresh division. Its
            // first row has five times the mass, and that row's shift
            // is the mass of one copy modulo five.
            if (r && (w.size()%5 || 5*w.size()>width)) continue;
            if (!divider && fifth(w))
                arc(i,p,w.substr(0,w.size()/5),0,true);
            arc(i,p,w,r,d!=0);
        }
        nodes[i].end=int(links.size());
    }

    std::vector<int> distance(bool backwards) const {
        // Costs are saturated at two since only one event is allowed.
        std::vector<int> dist(nodes.size(),2);
        dist[0]=0;
        std::deque<int> queue{0};
        while (!queue.empty()) {
            int u=queue.front();
            queue.pop_front();
            auto relax=[&](int v, bool event) {
                int next=dist[u]+int(event);
                if (dist[v]<=next) return;
                dist[v]=next;
                if (event) queue.push_back(v);
                else queue.push_front(v);
            };
            if (backwards) {
                for (int k=nodes[u].first; k>=0; k=links[k].prev)
                    relax(links[k].from,links[k].event);
            } else {
                for (int k=nodes[u].start; k<nodes[u].end; ++k)
                    relax(links[k].to,links[k].event);
            }
        }
        return dist;
    }
};

struct Light {
    std::vector<Thin> row;
    std::size_t explored=0, transitions=0, special=0;

    void load(bool press, int width) {
        Builder full(press,width);
        for (std::size_t i=0; i<full.nodes.size(); ++i) full.expand(int(i));
        explored=full.nodes.size();
        full.ids.clear();
        auto from=full.distance(false), to=full.distance(true);
        std::vector<int> index(explored,-1);
        row.clear();
        transitions=special=0;
        // Retain every possible cycle through a mass-one anchor with
        // exactly one event, even when it takes arbitrarily many sweeps.
        for (std::size_t i=0; i<explored; ++i) {
            if (from[i]+to[i]>1) continue;
            index[i]=int(row.size());
            string w=std::move(full.nodes[i].key);
            int d=w.back()-'0';
            w.pop_back();
            row.push_back({{},std::move(w),d});
        }
        for (auto &a : full.links) {
            if (from[a.from]+to[a.to]+int(a.event)>1) continue;
            auto &v=row.at(index[a.from]).edge[a.p];
            v.push_back({index[a.to],a.displacement,a.event});
            ++transitions;
            special+=a.event;
        }
    }

    void report(std::ostream &out, const string &name) const {
        out<<name<<" explored "<<explored<<" kept "<<row.size()
           <<" transitions "<<transitions<<" special "<<special<<'\n';
    }
};
} // namespace pulse
#endif
