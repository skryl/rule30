// Necessary tests for 5n+k -> m*n on the same normalized controller.
// The three sample inputs may each use a different number of sweeps.
// See Rule30/BobbinLogicTailResonanceQuotientShrink.lean.
#include "rebase_sweep.hpp"

namespace {
using rebase::Buffer;
using rebase::staircase;
using std::string;

struct Search {
    int limit;
    rebase::Sweeper engine;
    Buffer row[3], next[3], checkpoint;
    std::uint64_t visited=0, first=0, second=0, third=0;
    explicit Search(int budget) : limit(budget) {}

    // At zero, k copies of the normalized unit occupy the suffix of x.
    // Sample n adds 5n more, leaving the same initial cursor.
    void sample(const char *x, int base, int width, int charge,
                int phase, int k, int n, int m) {
        int cursor = (phase+k*charge)%5;
        int length = base+(k+5*n)*width;
        if (length>rebase::capacity) throw std::length_error("initial state exceeded buffer");
        char *a = row[n].data(), *b = next[n].data();
        std::memcpy(a,x,base+width);
        for (int i=base+width; i<length; ++i)
            a[i] = char('0'+(a[i-width]-'0'+charge)%5);
        for (int t=1; t<=limit; ++t) {
            length=engine.sweep(cursor,a,length,b);
            std::swap(a,b);
            if (!length) return; // All nonzero samples need a positive output.
            if (length<=base || (length-base)%width) continue;
            int total=(length-base)/width;
            if (n==2 && total!=2*m) continue;
            if ((phase+total*charge)%5!=cursor || std::memcmp(a,x,base+width)) continue;
            if (!staircase(a+base,length-base,width,charge)) continue;
            if (n==1) {
                ++second;
                sample(x,base,width,charge,phase,k,2,total);
            } else {
                ++third;
                std::cout<<"candidate "<<phase<<' '<<(base?string(x,base):"-")
                         <<' '<<charge<<' '<<string(x+base,width)<<' '<<k<<' '<<m<<'\n';
                return;
            }
        }
    }

    void zero(const char *x, int size, int start) {
        ++visited;
        char *a=row[0].data(), *b=next[0].data();
        int cursor=start, length=size, saved=-1, phase=-1;
        std::memcpy(a,x,size);
        for (int t=0; t<limit; ++t) {
            // Revisiting a whole state repeats previously tested successors.
            if (length==saved && cursor==phase && !std::memcmp(a,checkpoint.data(),length))
                return;
            if (!(t&(t+1))) {
                saved=length;
                phase=cursor;
                std::memcpy(checkpoint.data(),a,length);
            }
            length=engine.sweep(cursor,a,length,b);
            std::swap(a,b);
            if (length<size && !std::memcmp(a,x,length)) {
                int gap=size-length;
                for (int k=1; k<=gap; ++k) if (gap%k==0) {
                    int width=gap/k;
                    for (int s=0; s<5; ++s) {
                        if ((cursor+s*k)%5!=start || !staircase(x+length,gap,width,s)) continue;
                        ++first;
                        sample(x,length,width,s,cursor,k,1,0);
                    }
                }
            }
            if (!length) return;
        }
    }

    void run(int bound) {
        std::array<char,16> x{};
        std::uint64_t words=5;
        for (int n=1; n<=bound; ++n,words*=5) {
            for (std::uint64_t i=0; i<words; ++i) {
                auto r=i;
                for (int j=0; j<n; ++j,r/=5) x[j]=char('0'+r%5);
                for (int q=0; q<5; ++q) zero(x.data(),n,q);
            }
            std::cout<<"width "<<n<<" states "<<visited<<" zero "<<first
                     <<" one "<<second<<" two "<<third<<std::endl;
        }
    }
};
}  // namespace

int main(int argc, char **argv) {
    try {
        if (argc!=3) throw std::invalid_argument("expected width and sweep budget");
        int width=std::stoi(argv[1]), budget=std::stoi(argv[2]);
        if (width<1 || width>16 || budget<1 || budget>1000000)
            throw std::invalid_argument("expected width 1..16 and sweep budget 1..1000000");
        Search(budget).run(width);
    } catch (const std::exception &e) {
        std::cerr<<"Incomplete search: "<<e.what()<<'\n';
        return 2;
    }
}
