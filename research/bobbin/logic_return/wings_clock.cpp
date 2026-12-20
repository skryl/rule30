// Exhaust all exact six-sweep clock words, and also allow growth on
// either side of any number of regenerated pieces. See Wings.md.
#include "tail_pulse.hpp"
#include <iostream>
#include <tuple>

namespace {
using std::array;
using std::string;
using std::vector;
using pulse::shift;
using pulse::image;
using pulse::translate;

constexpr int n = 15625; // 5^6
constexpr int h = 6;

int phase(const string &s) {
    int p = 0;
    for (auto i=s.rbegin(); i!=s.rend(); ++i) p=p*5+(*i-'0');
    return p;
}

int rotate(int p) { return p/5+(n/5)*(p%5); }

struct Cell {
    int next=-1, prev=-1;
    string out;
};

struct End {
    int phase;
    std::size_t body, extra;
};

struct Arc {
    int target;
    std::size_t length, left, right;
};

class Check {
    vector<array<Cell,5>> table;
    vector<unsigned> safe;
    vector<vector<Arc>> adj;
    std::size_t anchors=0, exact=0, growing=0, cycles=0, longest=0;

    void prepare() {
        // The phase action of every digit is a permutation on histories.
        for (int p=0; p<n; ++p) {
            for (int d=0; d<5; ++d) {
                string u(1,char('0'+d));
                int q=0;
                for (int j=1; j<n; j*=5) {
                    int x=p/j%5;
                    q+=j*((x+shift(u))%5);
                    u=translate(image(u),x);
                }
                table[p][d].next=q;
                table[p][d].out=std::move(u);
                if (table[q][d].prev!=-1) throw std::logic_error("phase collision");
                table[q][d].prev=p;
            }
        }
        // A safe letter preserves its history and emits a nonempty
        // word of safe letters. Recompute until no more can be lost.
        for (int p=0; p<n; ++p) {
            unsigned m=31, prev;
            do {
                prev=m;
                for (int d=0; d<5; ++d) {
                    const auto &e=table[p][d];
                    if (e.next!=p || e.out.empty()) m&=~(1u<<d);
                    for (char c:e.out)
                        if (!(m&(1u<<(c-'0')))) m&=~(1u<<d);
                }
            } while (m!=prev);
            safe[p]=m;
        }
    }

    // Starting with the part of the anchor's image on one side,
    // force adjacent input letters in the outward reading direction.
    // A nonempty safe residual pins this endpoint for all extensions.
    End extend(int p, string pending, bool backwards) {
        if (backwards) std::reverse(pending.begin(),pending.end());
        int old=-1;
        string checkpoint;
        std::size_t at=0, next=0;
        while (at<pending.size()) {
            if (pending.size()>5000000)
                throw std::runtime_error("unresolved extension");
            if (safe[p] && std::all_of(pending.begin()+at,pending.end(),
                    [&](char c) { return safe[p] & (1u<<(c-'0')); })) {
                return {p,at,pending.size()-at};
            }
            if (at==next) {
                old=p;
                checkpoint=pending.substr(at);
                next=2*next+1;
            } else if (p==old && pending.size()-at==checkpoint.size() &&
                       pending.compare(at,string::npos,checkpoint)==0) {
                ++cycles;
                return {-1,0,0};
            }
            int d=pending[at++]-'0';
            if (backwards) p=table[p][d].prev;
            const auto &e=table[p][d];
            if (backwards) pending.append(e.out.rbegin(),e.out.rend());
            else {
                pending+=e.out;
                p=e.next;
            }
        }
        longest=std::max(longest,at);
        return {p,at,0};
    }

    void build() {
        for (int p=0; p<n; ++p) {
            for (int d=0; d<5; ++d) {
                const auto &e=table[p][d];
                for (std::size_t j=0; j<e.out.size(); ++j) {
                    if (e.out[j]!='0'+d) continue;
                    ++anchors;
                    auto l=extend(p,e.out.substr(0,j),true);
                    auto r=extend(e.next,e.out.substr(j+1),false);
                    if (l.phase<0 || r.phase<0) continue;
                    adj[l.phase].push_back({r.phase,l.body+1+r.body,l.extra,r.extra});
                    if (l.extra || r.extra) ++growing;
                    else ++exact;
                }
            }
        }
    }

    // The second layer means at least one persistent deposit was made.
    void paths() const {
        vector<int> seen(2*n,-1), work;
        int ordinary=0, productive=0;
        for (int p=0; p<n; ++p) {
            seen[p]=p;
            work.clear();
            work.push_back(p);
            int plain=1;
            for (std::size_t i=0; i<work.size(); ++i) {
                int x=work[i];
                for (const auto &e:adj[x%n]) {
                    int y=e.target+((x>=n || e.left || e.right)?n:0);
                    if (seen[y]==p) continue;
                    seen[y]=p;
                    work.push_back(y);
                    if (y<n) ++plain;
                }
            }
            if (p==rotate(p)) continue;
            bool a=seen[rotate(p)]==p, b=seen[rotate(p)+n]==p;
            ordinary+=a;
            productive+=b;
            if (p==phase("122420"))
                std::cout<<"start 122420 exact_reachable "<<plain
                         <<" layered_reachable "<<work.size()
                         <<" exact_clock "<<a<<" growing_clock "<<b<<'\n';
        }
        std::cout<<"nonconstant starts with exact clock "<<ordinary
                 <<" with productive clock "<<productive<<'\n';
    }

public:
    Check():table(n),safe(n),adj(n) {}
    void run() {
        prepare();
        build();
        std::cout<<"anchors "<<anchors<<" exact "<<exact<<" growing "<<growing
                 <<" repeats "<<cycles<<" longest "<<longest<<'\n';
        paths();
        for (const auto &link:array<std::pair<string,string>,4>{{
                {"122420","401414"},{"401414","420122"},
                {"420122","414401"},{"414401","122420"}}}) {
            for (const auto &e:adj[phase(link.first)])
                if (e.target==phase(link.second))
                    std::cout<<link.first<<" -> "<<link.second<<" core "<<e.length
                             <<" left "<<e.left<<" right "<<e.right<<'\n';
        }
    }
};
} // namespace

int main() {
    Check().run();
}
