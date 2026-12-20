// Infer passive histories from the two after-pop paths in tail_family.txt.
// Usage: fold_search M V <tail_family.txt
// The search bounds are normalized masses of the middle and storage unit.
// The terminal word, end branch and the shift from active to echo are free.
#include "fold_table.hpp"

namespace {
struct Row {
    int groups=0, first=0, len=0;
    std::uint16_t phase[maxGroups]{};
    char word[5*maxLength]{};

    void begin(string s) {
        if (s.empty() || s.size()>depth*maxGroups ||
            s.find_first_not_of("01234")!=string::npos)
            throw std::invalid_argument("expected 1..120 phases");
        first=(s.size()-1)%depth+1;
        // Replace the initial sweep by the final normalization sweep.
        s=s.substr(1)+'0';
        int i=0;
        for (int size=first; i<int(s.size()); i+=size, size=depth) {
            int index=0;
            for (int j=i+size-1; j>=i; --j) index=5*index+(s[j]-'0');
            phase[groups++]=index;
        }
    }
    string history() const {
        string s=tables[first].show(phase[0]);
        for (int i=1; i<groups; ++i) s+=tables[depth].show(phase[i]);
        return s;
    }
    bool feed(int digit, int cap, int i=0) {
        if (i==groups) {
            if (len==cap) return false;
            word[len++]=char('0'+digit);
            return true;
        }
        const Table &table=tables[i==0 ? first : depth];
        const Entry &e=table.entries[phase[i]][digit];
        phase[i]=e.next;
        for (unsigned j=e.start; j<e.start+e.len; ++j)
            if (!feed(table.out[j]-'0',cap,i+1)) return false;
        return true;
    }
};
using State = std::array<Row,2>;

// Every generated prefix and the chosen input are comparable. For a middle
// the two outputs begin with W, followed by shifted copies of the same V.
// For a storage unit both must equal W^5. Any overhang forces the next digit.
template<class Callback>
struct Search {
    Paths start;
    Digits caps;
    int limit;
    Callback complete;
    char input[maxLength]{};

    void walk(const State &state, int n) {
        complete(state,string_view_of(n));
        if (n==limit) return;
        int forced=-1;
        for (const auto &row: state) if (row.len>n) forced=row.word[n]-'0';
        for (int d=forced<0 ? 0 : forced; d<(forced<0 ? 5 : forced+1); ++d) {
            input[n]=char('0'+d);
            State next=state;
            bool good=true;
            for (int b=1; b>=0; --b) {
                Row &r=next[b];
                if (!r.feed((d+start[b][0]-'0')%5,caps[b]) ||
                    std::memcmp(input,r.word,std::min(n+1,r.len))) {
                    good=false;
                    break;
                }
            }
            if (good && !std::memcmp(next[0].word,next[1].word,
                                     std::min(next[0].len,next[1].len)))
                walk(next,n+1);
        }
    }
    std::string_view string_view_of(int n) const {return {input,std::size_t(n)};}
    void run() {
        State state{};
        for (int b=0; b<2; ++b) state[b].begin(start[b]);
        walk(state,0);
    }
};

template<class F>
void enumerate(Paths paths, Digits caps, int limit, F f) {
    Search<F>{paths,caps,limit,f}.run();
}

// Fold.storage. The output phases must be unchanged including the extra
// cursor 0. A nonempty unit is essential for distinct stack encodings.
bool stores(const Paths &paths, const string &v) {
    for (const string &p: paths) {
        string s=p.substr(1)+'0';
        if (drive(s,shift(p[0]-'0',v))!=std::make_pair(s,repeat(v,5))) return false;
    }
    return true;
}

struct Family {
    int mLimit, vLimit;
    std::map<Paths,std::vector<string>> cache;
    string key;
    Paths paths;
    Digits high;
    std::uint64_t jobs=0, returns=0, bare=0, literal=0, hits=0;

    Family(int m, int v) : mLimit(m), vLimit(v) {}

    // If the middle deposits no units, search V independently. Order of the
    // two passive histories has no effect on the set of available units.
    const std::vector<string> &units(Paths p) {
        if (p[0]>p[1]) std::swap(p[0],p[1]);
        auto [it,fresh]=cache.emplace(p,std::vector<string>{});
        auto &out=it->second;
        if (fresh) enumerate(p,{5*vLimit,5*vLimit},vLimit,
            [&](const State &s, std::string_view w) {
                int n=w.size();
                if (!n || s[0].len!=5*n || s[1].len!=5*n) return;
                for (int k=n; k<5*n; ++k)
                    if (s[0].word[k]!=w[k%n]) return;
                for (int b=0; b<2; ++b)
                    if (s[b].history()!=p[b].substr(1)+'0') return;
                if (!stores(p,string(w))) throw std::logic_error("unit replay failed");
                out.emplace_back(w);
            });
        return out;
    }

    void result(int q, const string &w, const Paths &p, const string &v, Digits a) {
        ++hits;
        std::cout<<"hit "<<key<<" "<<q<<" "<<(w.empty()?"-":w)<<" "
                 <<a[0]<<" "<<a[1]<<" "<<v<<" "<<p[0]<<" "<<p[1]<<"\n";
    }

    void middle(const State &s, std::string_view input) {
        const int n=input.size();
        Digits extra{s[0].len-n,s[1].len-n};
        if (extra[0]<0 || extra[1]<0 || extra[0]>vLimit*high[0] ||
            extra[1]>vLimit*high[1]) return;
        Paths e{s[0].history(),s[1].history()};
        int q=e[0].back()-'0';
        if (e[1].back()!=e[0].back()) return;
        Paths p;
        string w(input);
        for (int b=0; b<2; ++b) {
            const string &x=paths[b];
            if (drive(x.substr(1)+'0',shift(x[0]-'0',w))!=
                std::make_pair(e[b],string(s[b].word,s[b].len)))
                throw std::logic_error("middle replay failed");
            p[b]=char('0'+(x[0]-'0'+q)%5)+e[b].substr(0,e[b].size()-1);
        }
        if (n) ++returns;
        if (extra[0]+extra[1]==0) {
            if (n) ++bare;
            for (const string &v: units(p)) result(q,w,p,v,{0,0});
            return;
        }
        // At least one deposit forces V once its length is known.
        int j=extra[0]>extra[1]?0:1;
        for (int length=1; length<=std::min(vLimit,extra[j]); ++length) {
            if (extra[0]%length || extra[1]%length) continue;
            Digits a{extra[0]/length,extra[1]/length};
            if (a[0]>high[0] || a[1]>high[1]) continue;
            string tail(s[j].word+n,extra[j]);
            if (tail!=repeat(tail.substr(0,length),a[j])) continue;
            string v=shift(5-q,tail.substr(0,length));
            if (v=="1") ++literal; // the normalized image of [2]
            if (stores(p,v)) result(q,w,p,v,a);
        }
    }
    void run() {
        ++jobs;
        if (high[0]<0 || high[0]>4 || high[1]<0 || high[1]>4)
            throw std::invalid_argument("deposit bounds must be 0..4");
        enumerate(paths,{mLimit+vLimit*high[0],mLimit+vLimit*high[1]},mLimit,
             [this](const State &s, std::string_view w) {middle(s,w);});
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc!=3) throw std::invalid_argument("usage: fold_search M V <tail_family.txt");
    int m=std::stoi(argv[1]), v=std::stoi(argv[2]);
    if (m<0 || v<1 || m>maxLength || v>maxLength)
        throw std::invalid_argument("bounds must satisfy 0<=M<=20 and 1<=V<=20");
    for (int i=1; i<=depth; ++i) tables[i].build(tables[i-1]);
    Family f(m,v);
    string a,b,u,suffix;
    while (std::cin>>f.key) {
        if (!(std::cin>>f.paths[0]>>f.paths[1]>>f.high[0]>>f.high[1]>>a>>b>>u>>suffix))
            throw std::invalid_argument("expected nine columns per family");
        f.run();
    }
    std::cout<<"families "<<f.jobs<<" positive_returns "<<f.returns
             <<" no_deposit "<<f.bare<<" positive_literal_deposit "<<f.literal
             <<" unit_pairs "<<f.cache.size()<<" hits "<<f.hits<<"\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
