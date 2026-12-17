// One-slot writer overlay for four one-appendant rows. No column
// addresses, future appointments, head periods or tail periods as input.
#include "track_chime_flags.hpp"

namespace {
constexpr int origin=21; // rim 14 + seven
constexpr int first=126-origin;
constexpr U cycle=U(1)<<origin;

struct Ray {
    int phase=0;
    bool held=false, incoming=false;

    bool step(bool active, bool expired, int tag, int rule) {
        bool select=incoming && expired && (tag!=2 || phase==(rule?3:5));
        if(incoming) phase=(phase+1)%8;
        bool out=(incoming && !expired) || (active && held);
        if(active) held=select;
        incoming=false;
        return out;
    }
};

struct Network {
    Ray rays[first+1];
    int rule=0,tape=0,phase=0;
    bool skipped=false;
    bool startup() {
        if(!skipped) {skipped=true; return false;}
        int a=phase;
        phase=(phase+1)%8;
        return a==(tape?3:5);
    }
};

// Only for printing first visits and retries. Nothing below supplies
// control signals to the network.
struct Monitor {
    int count=0, deepest=first+1;
    bool ended=false;
    void observe(int i, U t, int k, int tag) {
        if((ended && tag!=0) || (!ended && k>=deepest)) return;
        std::cout<<i<<' '<<count++<<' '<<t<<' '<<k-112<<' '<<tag<<std::endl;
        deepest=k;
        ended=(tag==0);
    }
};
}

int main(int argc,char **argv) try {
    if(argc!=3) throw std::invalid_argument("backend and visits required");
    std::string backend=argv[1];
    int target=std::stoi(argv[2]);
    if(target<1||target>3) throw std::invalid_argument("choose 1 to 3 visits");
    auto step=select_backend(backend,scalar,avx2,avx512);
    Board b;
    Network net[rows];
    Monitor log[rows];
    for(int i=0;i<rows;++i) {
        auto &a=net[i];
        if(!(std::cin>>b.half[0].raw[i]>>b.half[1].raw[i]>>a.tape>>a.rule))
            throw std::invalid_argument("four packed seeds and input/table bits required");
        b.half[1].flag[0][i]=rim;
    }
    std::cout<<backend<<std::endl;
    // Batch the 21 binary divide-by-two stages as one bounded
    // counter. The first pulse reaches the output at tick origin.
    U toFront=origin,t=0;
    for(;;) {
        if(t<=126) b.imprint(int(t));
        U budget=toFront ? toFront : cycle;
        int pending=0;
        for(int i=0;i<rows;++i) {
            auto &a=net[i];
            b.half[0].watch[i]=b.half[1].watch[i]=0;
            if(log[i].count==target) continue;
            if(!toFront) a.rays[first].incoming=a.startup();
            // Western receivers use the preceding tick's outputs.
            for(int k=0;k<=first;++k) {
                auto &r=a.rays[k];
                if(!r.incoming && !r.held) continue;
                int tag=b.tag(i,k);
                bool expired=tag>=0 && b.bit(i,k,3);
                if(r.incoming && expired) log[i].observe(i,t,k,tag);
                if(log[i].count==target) break;
                bool out=r.step(tag>=0,expired,tag,a.rule);
                if(r.held) b.half[k/64].watch[i]|=U(1)<<(k%64);
                if(out) {
                    if(k==0) throw std::runtime_error("ray band too short");
                    a.rays[k-1].incoming=true;
                    budget=1;
                }
            }
            if(log[i].count<target) ++pending;
        }
        if(!pending) break;
        if(!toFront) toFront=cycle;
        if(t<126) budget=1;
        if(t>=U(1)<<35) throw std::runtime_error("writer did not arrive");
        U used=step(b,budget);
        t+=used;
        toFront-=used;
    }
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
