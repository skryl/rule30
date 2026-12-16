// The reader advances only on raw profile matches. The tick number
// is for the finite replay budget and output trace, never for a launch.
#include "track_chime_ribbon_kernel.hpp"
#include <iostream>

namespace {
using namespace ribbon;

struct Profile {
    U lo=0, hi=0;
    Profile operator^(Profile y) const { return {lo^y.lo, hi^y.hi}; }
    bool matches(Profile mask) const { return !((lo&mask.lo)|(hi&mask.hi)); }
    void add(U j) { (j<64 ? lo : hi) |= U(1)<<(j%64); }
};
struct Station {
    I depth;
    Profile phase, old, latest, changed;
    U level;
    bool ready=false;
};

class Reader {
    // x[j] is at site e + t + j - margin. The complete east suffix
    // and the previous 128 positions are closed under this update.
    static constexpr I margin=128;
    I edge;
    U words, until;
    Update advance;
    std::vector<U> x;
    U t=0;
    Profile previous, marks, reference;
    unsigned group=0;
    bool starting=false, watching=false;
    std::vector<Station> stations;
    std::vector<I> levels;
    bool split;

    U bit(I j) const {
        if (j<0 || U(j)>=64*words) throw Limit{};
        return (x[j/64]>>(j%64))&1;
    }
    Profile raw() const { return {x[0],x[1]}; }

    void step() {
        if (t==until) throw Limit{};
        advance(x.data(),words);
        ++t;
        if (starting && raw().matches(stations.back().old)) {
            starting=false;
            watching=true;
            reference=raw();
            std::cout<<"reference "<<t<<'\n';
        }
        if (watching && bit(margin-stations.back().depth+1)) {
            watching=false;
            stations.back().changed=raw()^reference;
            stations.back().ready=true;
            std::cout<<"ready "<<t<<'\n';
        }
        // All old marks were initially zero. Find the first joint
        // return, then add the nearest new high west of the marker.
        if (raw().matches(marks)) {
            I d=1;
            while (!bit(margin-d)) ++d;
            Profile enlarged=marks;
            enlarged.add(margin-d);
            std::cout<<"mark "<<t<<' '<<d<<'\n';
            if (group==1) {
                if (starting || watching) throw std::logic_error("overlapping calibration");
                stations.push_back({d,marks,previous,enlarged,{},levels.size()});
                starting=!split;
            }
            levels.push_back(d);
            previous=marks;
            marks=enlarged;
            group=(group+1)%3;
        }
    }
    void returns(Profile q, Profile base, U k) {
        for (; k; --k) {
            do { step(); } while (!(raw()^base).matches(q));
        }
    }
    void separated(const std::vector<U> &table, U commands) {
        for (U i=0; i<commands; ++i) {
            if (i>=stations.size()) throw std::logic_error("missing station");
            const Station slot=stations[i];
            const Profile q=slot.phase, p=stations.back().latest;
            I westDepth=slot.depth, eastDepth=levels.at(slot.level-1);
            U west=bit(margin-westDepth), east=bit(margin-eastDepth);
            U twice=(east || west) ? 0 : table[i%table.size()];
            U held=0;
            if (twice) {
                // Retain only the upper nonconstant part of the mask.
                Profile keep;
                for (U j=slot.level+3; j<=stations.back().level; ++j) {
                    keep.add(margin-levels[j]);
                    ++held;
                }
                reference={x[0]&keep.lo,x[1]&keep.hi};
            }
            std::cout<<"pair "<<t<<' '<<t<<' '<<edge+I(t)-eastDepth<<' '
                     <<west<<east<<' '<<stations.size()-1<<' '<<edge+I(t)-westDepth
                     <<' '<<held<<'\n';
            if (east || i+1==commands) break;
            if (twice) returns(p,reference,twice);
            returns(q,{},west ? 15 : 16);
        }
    }
public:
    Reader(I e, const std::string &x0, U budget, Update update, bool separatedMode):
        edge(e),words((margin+x0.size()+63)/64),until(budget),advance(update),x(words+8),split(separatedMode) {
        for (U j=0; j<x0.size(); ++j)
            if (x0[j]=='1') x[(margin+j)/64]|=U(1)<<((margin+j)%64);
    }
    void run(const std::vector<U> &table, U commands) {
        I origin=margin-edge;
        U initial=bit(origin);
        do { step(); } while (bit(--origin)==initial);
        std::cout<<"wake "<<t<<'\n';
        for (unsigned i=0; i<4; ++i) step();
        if (split) return separated(table,commands);

        for (std::size_t i=0; i<commands; ++i) {
            if (i>=stations.size() || !stations[i].ready)
                throw std::logic_error("uncalibrated station");
            const Station slot=stations[i];
            const Profile p=stations.back().latest, q=slot.phase;
            const Profile base=raw();
            U arm=t;
            while (!(raw()^base^slot.changed).matches(q)) {
                step();
                if ((raw()^base).matches(q) || (raw()^base).matches(p))
                    throw std::logic_error("missed return before contact");
            }
            U west=bit(margin-slot.depth), east=bit(margin-slot.depth+1);
            std::cout<<"pair "<<arm<<' '<<t<<' '<<edge+I(t)-slot.depth+1<<' '
                     <<west<<east<<' '<<stations.size()-1<<std::endl;
            if (east || i+1==commands) break;
            U twice=west ? 0 : table[i%table.size()];
            if (twice) returns(p,base,twice);
            returns(q,twice ? raw() : base,west ? 15 : 16);
        }
    }
};
} // namespace

int main(int argc,char **argv) try {
    std::ios::sync_with_stdio(false);
    bool split=argc==3 && std::string(argv[2])=="--split";
    if (argc!=2 && !split) throw std::invalid_argument("usage: track_chime_gauge backend [--split]");
    std::string name=argv[1], bits;
    auto update=simd::select_backend(name,scalar,wide,wider);
    I e;
    U limit;
    if (!(std::cin>>e>>bits>>limit) || e < -16384 || e>1 ||
        bits.size()>16385 || bits[0]!='1' || bits.find_first_not_of("01")!=bits.npos ||
        e+I(bits.size())<1 || limit>(U(1)<<30))
        throw std::invalid_argument("expected left edge, finite patch and horizon");
    std::cout<<"backend "<<name<<'\n';
    U commands;
    if (!(std::cin>>commands) || !commands) throw std::invalid_argument("positive command limit required");
    std::vector<U> table;
    U k;
    while (std::cin>>k) table.push_back(k);
    if (!std::cin.eof() || table.empty()) throw std::invalid_argument("expected finite table");
    Reader(e,bits,limit,update,split).run(table,commands);
} catch (Limit) {
    std::cout<<"limit\n";
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
