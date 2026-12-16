// Finite writer overlay for four one-appendant rows. No column
// addresses, future appointments, head periods or tail periods as input.
#include "track_chime_flags.hpp"

namespace {
constexpr int origin=21; // rim 14 + seven
constexpr int first=126-origin;
constexpr U cycle=U(1)<<origin;

struct Ray {
    enum Role {fresh,transparent,high,low,empty};
    Role role=fresh;
    int width=0,index=0,phase=0;
    bool inputs[529]{};
    bool incoming=false;

    bool owns() const { return role>=high; }
    bool consume(bool pulse, bool active, int rule) {
        if(!owns()) return pulse;
        bool select=false;
        if(pulse) {
            select=role==low || phase==(role==high ? 2+rule : 0);
            phase=(phase+1)%8;
        }
        if(select && !active) throw std::runtime_error("unaligned pulse");
        if(!active) return false;
        bool send=inputs[index];
        inputs[index]=select;
        index=(index+1)%width;
        return send;
    }
};

struct Network {
    Ray rays[first+1];
    int rule=0,tape=0,writers=0,skipped=0,phase=0;
    bool startup() {
        if(skipped<76) {++skipped; return false;}
        int a=phase;
        phase=(phase+1)%8;
        return a==2+tape;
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
            if(a.writers==target) continue;
            if(!toFront) a.rays[first].incoming=a.startup();
            // Western receivers use the preceding tick's outputs.
            for(int k=0;k<=first;++k) {
                auto &r=a.rays[k];
                bool f=r.incoming;
                if(!r.owns() && !f) continue;
                r.incoming=false;
                int tag=b.tag(i,k);
                if(r.role==Ray::fresh && f) {
                    if(tag<0) throw std::runtime_error("first pulse missed active flag");
                    if(b.bit(i,k,3)) {
                        r.role=tag==0 ? Ray::high : tag==1 ? Ray::low : Ray::empty;
                        r.width=tag==0 ? 529 : tag==1 ? 265 : 133;
                        std::cout<<i<<' '<<a.writers++<<' '<<t<<' '<<k-112<<' '<<tag<<std::endl;
                        if(a.writers==target) break;
                    } else r.role=Ray::transparent;
                }
                bool out=r.consume(f,tag>=0,a.rule);
                if(r.owns()) b.half[k/64].watch[i]|=U(1)<<(k%64);
                if(out) {
                    if(k==0) throw std::runtime_error("ray band too short");
                    a.rays[k-1].incoming=true;
                    budget=1;
                }
            }
            if(a.writers<target) ++pending;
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
