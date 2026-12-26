// Necessary first-sweep profile size for uniform Trio division.
// The quotient test and the phase capacity proof are in
// BobbinLogicReturnCyclerTwinProductInlet.lean. This larger finite
// search is independent native code. See CyclerTwinProductInlet.md.
#include "tail_pulse.hpp"
#include <iostream>
#include <set>

namespace {
using pulse::image;
using pulse::shift;
using pulse::translate;
using std::array;
using std::string;
using std::vector;
using Key = std::uint16_t;

const string unit = "0013223";
constexpr int depth = 20;
constexpr int prefix = 6;
constexpr int keys = 625;  // 5^(prefix-2)

string copies(const string &word, int count) {
    string out;
    while (count--) out+=word;
    return out;
}

int encode(const string &s) {
    int n=0;
    for (char c:s) n=n*5+(c-'0');
    return n;
}

string decode(int n, int width) {
    string s(width,'0');
    for (int i=width-1; i>=0; --i,n/=5) s[i]+=char(n%5);
    return s;
}

string act(const string &p, string w) {
    string q;
    for (char c:p) {
        q+=char('0'+(c-'0'+shift(w))%5);
        w=translate(image(w),c-'0');
    }
    return q;
}

struct Vertex {
    array<int,5> next = {-1,-1,-1,-1,-1};
    bool caught = false;
};

struct Route {
    vector<Key> left, right;
};

class Screen {
    vector<Vertex> trie{1};
    std::set<string> paths;
    array<vector<Route>,5> lane;
    array<array<Key,keys>,5> forward{}, inverse{};
    vector<int> head, link;
    std::uint64_t matches=0, survivors=0;
    int leaves=0;

    // 'row' is the image at phase 0 of five units or their descendants.
    // Hereditary pruning only uses nonzero shift, never a mass cap.
    void visit(const string &row, const string &p, bool clean) {
        if (p.size()==depth) {
            int j=0;
            for (char c:p) {
                int k=trie[j].next[c-'0'];
                if (k<0) {
                    k=trie[j].next[c-'0']=int(trie.size());
                    trie.emplace_back();
                }
                j=k;
            }
            trie[j].caught=clean;
            paths.insert(p.substr(0,prefix));
            ++leaves;
            return;
        }
        for (int q=0; q<(p.empty()?1:5); ++q) {
            string w=translate(row,q), v=image(w);
            int d=shift(w);
            // Terminal equality after one respelling, including zero slope.
            // A possible early return would invalidate the long-path screen.
            int a=int(v.size()/5);
            if (v.size()%5==0 && d==2*a%5 && v==image(copies(unit,a)))
                throw std::logic_error("possible early return on "+p+char('0'+q));
            if (d==0) visit(v,p+char('0'+q),w.find('3')==string::npos);
        }
    }

    void prepare() {
        visit(image(copies(unit,5)),"",false);
        // A forced tail of fours ends on a block without label 3.
        // Once both the block and the quotient-zero row exclude 3,
        // phase 4 preserves that alphabet forever.
        for (int i=int(trie.size())-1; i>=0; --i) {
            int j=trie[i].next[4];
            if (j>=0) trie[i].caught=trie[j].caught;
        }
        for (int d=0; d<5; ++d) {
            for (int i=0; i<keys; ++i) {
                string s=act(decode(i,prefix-2),string(1,char('0'+d)));
                auto j=Key(encode(s));
                forward[d][i]=j;
                inverse[d][j]=Key(i);
            }
            for (int i=0; i<keys; ++i)
                if (inverse[d][forward[d][i]]!=i)
                    throw std::logic_error("phase action did not permute");
        }
        for (const string &p:paths) {
            int r=p[1]=='2'?3:p[1]=='3'?1:4;
            if ((2*r+1)%5!=p[1]-'0')
                throw std::logic_error("unexpected second phase");
            Key x=Key(encode(act(p,copies(unit,r)).substr(1,prefix-2)));
            Key y=Key(encode(p.substr(2)));
            lane[r].push_back({{x},{y}});
        }
        std::cout<<"neutral "<<leaves<<" prefixes "<<lane[1].size()
                 <<' '<<lane[3].size()<<' '<<lane[4].size()<<'\n';
    }

    // At odd lengths append a letter to the left half. At even
    // lengths prepend one to the right half, using the inverse action.
    void grow(int m) {
        for (int r:{1,3,4}) for (auto &b:lane[r]) {
            if (m%2) {
                int n=int(b.left.size());
                b.left.resize(5*n);
                for (int i=n-1; i>=0; --i) {
                    int j=b.left[i];
                    for (int p=0; p<5; ++p)
                        b.left[5*i+p]=forward[(p+2*r)%5][j];
                }
            } else {
                int n=int(b.right.size());
                b.right.resize(5*n);
                for (int i=0; i<n; ++i) {
                    int j=b.right[i];
                    for (int p=0; p<5; ++p)
                        b.right[p*n+i]=inverse[(p+2*r)%5][j];
                }
            }
        }
    }

    bool viable(int r, const string &x) const {
        string w=image(copies(unit,r))+translate(x,2*r);
        int j=trie[0].next[0], q=(2*r+1)%5;
        for (int i=1; i<depth; ++i) {
            if (q==4 && trie[j].caught && w.find('3')==string::npos) return false;
            j=trie[j].next[q];
            if (j<0) return false;
            int next=(q+shift(w))%5;
            w=translate(image(w),q);
            q=next;
        }
        return true;
    }

    void search(int m) {
        int n=int(lane[1][0].right.size()), l=int(lane[1][0].left.size());
        link.resize(n);
        matches=survivors=0;
        for (const auto &a:lane[4]) for (const auto &b:lane[1]) {
            std::fill(head.begin(),head.end(),-1);
            for (int j=0; j<n; ++j) {
                int k=a.right[j]*keys+b.right[j];
                link[j]=head[k];
                head[k]=j;
            }
            for (int i=0; i<l; ++i) {
                int k=a.left[i]*keys+b.left[i];
                for (int j=head[k]; j>=0; j=link[j]) {
                    for (const auto &c:lane[3]) if (c.left[i]==c.right[j]) {
                        ++matches;
                        auto x=decode(i,(m+1)/2)+decode(j,m/2);
                        if (viable(4,x) && viable(1,x) && viable(3,x)) {
                            if (++survivors==1) std::cout<<"candidate "<<x<<'\n';
                        }
                        break;
                    }
                }
            }
        }
        std::cout<<"mass "<<m<<" matched "<<matches
                 <<" remaining "<<survivors<<std::endl;
    }

public:
    Screen(): head(keys*keys) {}
    void run(int limit) {
        prepare();
        for (int m=0; m<=limit; ++m) {
            if (m) grow(m);
            search(m);
        }
    }
};
}

int main(int argc, char **argv) {
    int m=argc==2?std::stoi(argv[1]):16;
    if (argc>2 || m<0 || m>16) throw std::invalid_argument("mass must be in 0..16");
    Screen().run(m);
}
