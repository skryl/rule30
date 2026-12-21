// Finite check used by the three-sweep charged divider obstruction.
// Each board consists of five pairs of entering phases. Slot i processes
// the input shifted by i, independently of the other four slots.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int boards = 25*25*25*25*25;
using Board = std::array<int,5>;

struct Edge {
    int dest, cost;
};

std::array<std::array<Edge,5>,25> edges;

int feed(int &phase, int x, int out[]) {
    if (x==3) {
        phase=(phase+1)%5;
        return 0;
    }
    out[0]=(phase+(x==0 ? 0 : x==2 ? 1 : 2))%5;
    if (x!=4) return 1;
    out[1]=(phase+3)%5;
    return 2;
}

Edge lane(int k, int x) {
    int p=k%5, q=k/5, cost=0;
    int row[2], col[2], last[2];
    int n=feed(p,x,row);
    for (int i=0; i<n; ++i) {
        int m=feed(q,row[i],col);
        for (int j=0; j<m; ++j) {
            int r=0;
            cost+=feed(r,col[j],last);
        }
    }
    return {p+5*q,cost};
}

Board decode(int k) {
    Board s;
    for (auto &i:s) {
        i=k%25;
        k/=25;
    }
    return s;
}

int rotate(int k) { return k/25+(k%25)*(boards/25); }

Edge step(const Board &s, int x) {
    int cost=0, k=0;
    for (int i=4; i>=0; --i) {
        auto e=edges[s[i]][(x+i)%5];
        k=k*25+e.dest;
        cost+=e.cost;
    }
    return {k,cost};
}

// Iterated lower bounds on the required potential. The proof only uses
// the subsequent checks, independent of convergence or minimality.
std::vector<int8_t> potential() {
    std::vector<int8_t> value(boards), fresh(boards);
    for (int n=0; n<8; ++n) {
        for (int k=0; k<boards; ++k) {
            Board s=decode(k);
            int best=0;
            for (int x=0; x<5; ++x) {
                auto e=step(s,x);
                best=std::max(best,1-e.cost+value[e.dest]);
            }
            fresh[k]=best;
        }
        value.swap(fresh);
    }
    return value;
}

void check() {
    const auto value=potential();
    std::vector<uint8_t> equality(boards);
    int tight=0;
    for (int k=0; k<boards; ++k) {
        if (value[k]!=value[rotate(k)])
            throw std::runtime_error("potential changes under rotation");
        Board s=decode(k);
        for (int x=0; x<5; ++x) {
            auto e=step(s,x);
            int slack=value[k]+e.cost-1-value[e.dest];
            if (slack<0) throw std::runtime_error("bad edge inequality");
            if (slack==0) {
                equality[k]|=1<<x;
                ++tight;
            }
        }
    }
    std::cout<<"boards "<<boards<<" edges "<<5*boards<<" tight "<<tight<<'\n';

    std::vector<int> reached(boards,-1), todo;
    int starts=0;
    size_t max_seen=0;
    for (int k=0; k<boards; ++k) if (equality[k]) {
        ++starts;
        std::array<int,4> forbidden;
        int r=k;
        for (int &f:forbidden) f=r=rotate(r);
        reached[k]=k;
        todo.clear();
        todo.push_back(k);
        for (size_t j=0; j<todo.size(); ++j) {
            int src=todo[j];
            Board s=decode(src);
            for (int x=0; x<5; ++x) if (equality[src]&(1<<x)) {
                int dst=step(s,x).dest;
                // Check before deduplication, including when a rotation
                // fixes the initial board and a positive cycle matters.
                for (int f:forbidden) if (dst==f)
                    throw std::runtime_error("reachable rotation");
                if (reached[dst]!=k) {
                    todo.push_back(dst);
                    reached[dst]=k;
                }
            }
        }
        max_seen=std::max(max_seen,todo.size());
    }
    std::cout<<"starts "<<starts<<" max-reached "<<max_seen<<" rotations 0\n";
}
}

int main(int argc, char **argv) {
    try {
        bool trace=argc==2 && std::string(argv[1])=="--lanes";
        if (argc>1 && !trace) throw std::invalid_argument("usage: duo-three [--lanes]");
        for (int k=0; k<25; ++k) for (int x=0; x<5; ++x) {
            auto e=edges[k][x]=lane(k,x);
            if (trace) std::cout<<k<<' '<<x<<' '<<e.dest<<' '<<e.cost<<'\n';
        }
        if (!trace) check();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
