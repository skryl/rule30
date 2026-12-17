#include "track_chime_flags.hpp"

namespace {
struct Cursor {
    U ready=0,tail=0;
    int k=126,left=0,visits=0,rule=0;
    bool append=false;
};
}

int main(int argc,char **argv) try {
    if(argc!=3) throw std::invalid_argument("backend and visits required");
    std::string backend=argv[1];
    int target=std::stoi(argv[2]);
    if(target<1||target>3) throw std::invalid_argument("choose 1 to 3 visits");
    auto step=select_backend(backend,scalar,avx2,avx512);
    Board b;
    Cursor cursor[rows];
    for(int i=0;i<rows;++i) {
        auto &a=cursor[i];
        if(!(std::cin>>b.half[0].raw[i]>>b.half[1].raw[i]>>a.ready>>a.tail>>a.rule))
            throw std::invalid_argument("four rows required");
        b.half[1].flag[0][i]=rim;
    }
    std::cout<<backend<<std::endl;
    U t=0;
    for(;;) {
        if(t<=126) b.imprint(int(t));
        U budget=none;
        int pending=0;
        for(int i=0;i<rows;++i) {
            auto &a=cursor[i];
            b.half[0].watch[i]=b.half[1].watch[i]=0;
            if(a.visits==target) continue;
            ++pending;
            int tag=b.tag(i,a.k);
            if(a.left && tag>=0 && !--a.left && a.append) {
                a.ready=t+(a.rule ? 3 : 2)*a.tail;
                a.tail*=8;
            }
            if(!a.left && t>=a.ready) {
                if(tag<0) throw std::runtime_error("selected flag not active");
                if(b.bit(i,a.k,3)) {
                    // rim=14. Labels 0,1,2 mean high,low,empty.
                    std::cout<<i<<' '<<a.visits++<<' '<<t<<' '<<a.k-112<<' '<<tag<<std::endl;
                    a.left=tag==0 ? 529 : tag==1 ? 265 : 133;
                    a.append=tag==0;
                } else {
                    if(!a.k) throw std::runtime_error("ray band too short");
                    --a.k;
                    budget=1;
                }
            }
            if(a.visits==target) {--pending;continue;}
            if(a.left) b.half[a.k/64].watch[i]=U(1)<<(a.k%64);
            else if(t<a.ready) budget=std::min(budget,a.ready-t);
        }
        if(!pending) break;
        if(t<126) budget=1;
        if(t>=U(1)<<35) throw std::runtime_error("signal did not arrive");
        budget=std::min(budget,(U(1)<<35)-t);
        t+=step(b,budget);
    }
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
