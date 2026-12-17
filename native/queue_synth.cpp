// Synthesize a common *bounded* fixture for a NAND queue on stationary sites.
// Output columns are solved from right to left. Each bit in a History is
// a test case. During enumeration each bit of a SIMD word is a candidate.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>

namespace {
using namespace simd;

struct Options {
    int n=2, gap=0, stride=0, steps=0, tests=0, seed=1;
    std::string backend="auto";
    bool paired=false;

    Options(int argc, char** argv) {
        for (int i=1; i<argc; i+=2) {
            std::string flag=argv[i];
            if (i+1==argc) throw std::invalid_argument("missing value for "+flag);
            std::string arg=argv[i+1];
            if (flag=="--backend") { backend=arg; continue; }
            if (flag=="--reader") {
                if (arg!="single" && arg!="xor") throw std::invalid_argument("expected single or xor");
                paired=arg=="xor";
                continue;
            }
            size_t end;
            int value=std::stoi(arg,&end);
            if (end!=arg.size() || value<1) throw std::invalid_argument("expected a positive integer");
            if (flag=="--queue") n=value;
            else if (flag=="--gap") gap=value;
            else if (flag=="--stride") stride=value;
            else if (flag=="--steps") steps=value;
            else if (flag=="--write-tests") tests=value;
            else if (flag=="--seed") seed=value;
            else throw std::invalid_argument("unknown option "+flag);
        }
        if (n<2 || n>4) throw std::invalid_argument("queue length must be 2..4");
        if (!gap) gap=n==2?24:n==3?25:23;
        if (!stride) stride=n==2?192:n==3?225:230;
        if (!steps) steps=3*n;
        if (!tests) tests=n==2?8:2;
        if (gap<2 || gap>32 || (paired && gap>25) || stride<gap*(n+1) || stride>8192 ||
            steps<n+1 || steps>65536 || tests<2 || tests>(2<<n) || (2<<n)+tests+4>64)
            throw std::invalid_argument("unsupported geometry, horizon or case count");
    }
};

struct Trials {
    const Options& p;
    int inputs, count;
    U mask;
    std::vector<int> state;
    explicit Trials(const Options& plan):p(plan), inputs(2<<p.n), count(inputs+p.tests+4),
        mask(count==64?none:(U(1)<<count)-1), state(count) {
        std::iota(state.begin(),state.begin()+inputs,0);
        // Diagnostics on additional copies. The last two regular inputs
        // have all queue cells high and vary only in the register.
        for(int j=0;j<p.tests;j++)state[inputs+j]=inputs-p.tests+j;
        for(int j=0;j<4;j++)state[count-4+j]=inputs-2+j%2;
    }
    U values(int slot) const {
        U signature=0;
        for(int c=0;c<count;c++)signature |= U((state[c]>>slot)&1)<<c;
        return signature;
    }
    void advance(){
        for(int& x:state)x=(x>>1)|(((x&3)!=3)<<p.n);
    }
    U perturb(int step,int slot) {
        U flip=0;
        if(step==1 && slot==p.n)flip=(((U(1)<<p.tests)-1)<<inputs)|(U(3)<<(count-2));
        if(step==p.n && slot==1)flip=U(15)<<(count-4);
        for(int c=inputs;c<count;c++)if((flip>>c)&1)state[c]^=1<<slot;
        return flip;
    }
};

// Write y_i(t)=x_t(i+t). Its recurrence is y_i(t+1) = y_i(t) XOR
// (y_{i+1}(t) OR y_{i+2}(t)). The two adjacent traces on the right
// determine a new column once we pick its bit at tick zero.
struct History {
    int horizon;
    std::vector<U> a,b;
    std::string reversed;
    explicit History(int end):horizon(end),a(end+1),b(end+1){}
    void add(U bit,char letter,int when=-1,U flip=0) {
        reversed+=letter;
        for(int t=0;t<horizon;t++){
            if(t==when)bit^=flip;
            U next=bit^(a[t]|b[t]);
            b[t]=a[t];a[t]=bit;bit=next;
        }
        b[horizon]=a[horizon];a[horizon]=bit;
    }
    void fixed(int bit,int when=-1,U flip=0) { add(U{}-bit,char('0'+bit),when,flip); }
    void commit(U word,int width,int t,U flip=0){
        for(int j=width-1;j>=0;j--)fixed((word>>j)&1, j==0?t:-1, flip);
    }
    std::string patch() const { return {reversed.rbegin(),reversed.rend()}; }
};

// Each call examines 'width' new sites. Later choices are strictly to
// their left in y coordinates, so no previously fixed sample can change.
struct Query {
    const Trials& trials;
    const History &main,&other;
    U goal,offset,second;
    int time;
    bool paired;
    bool pin;
};

struct Result { U x=none, y=none; };

template<class V>
__attribute__((always_inline)) inline void evaluate(
    const History& h, int time, int width, int c, const V* bits, V& result) {
    alignas(64) V row[34];
    std::memcpy(row,bits,width*sizeof(V));
    for(int t=0;t<time;t++){
        row[width]=V{}-U((h.a[t]>>c)&1);
        row[width+1]=V{}-U((h.b[t]>>c)&1);
        const int n=std::min(width,2*(time-t)-1);
        for(int j=0;j<n;j++)row[j]^=row[j+1]|row[j+2];
    }
    result=row[0];
}

template<class V>
__attribute__((always_inline)) inline Result find(const Query& q) {
    constexpr int lanes=sizeof(V)/sizeof(U), batch=64*lanes;
    const int width=q.trials.p.gap, cases=q.trials.count, inputs=q.trials.inputs;
    const U count=U(1)<<width;
    std::vector<int> ids(width);
    std::iota(ids.begin(),ids.end(),0);
    alignas(64) V pattern[32]{},bits[32]{};
    V valid;
    int low;
    initialize(pattern,ids,low,valid);
    // Optional two-site reader. Independent strips are separated by more
    // than twice the horizon. Look for signatures whose XOR is the goal.
    std::unordered_map<U,U> seen[2];
    // A fixed block size gives scalar, AVX2 and AVX-512 the same tie break.
    for(U block=0;block<count;block+=512)for(int side=0;side<=int(q.paired);side++) {
        for(U base=block;base<std::min(count,block+512);base+=batch) {
            U offset=(side?q.second:q.offset)&(count-1);
            for(int j=0;j<low;j++)bits[j]=pattern[j]^(V{}-U((offset>>j)&1));
            for(int j=low;j<width;j++)bits[j]=V{}-U(((base^offset)>>j)&1);
            V live=valid;
            U outputs[64][lanes];
            for(int c=0;c<cases;c++) {
                V result;
                evaluate(side?q.other:q.main,q.time,width,c,bits,result);
                if(!q.paired){
                    live &= ~(result^(V{}-U((q.goal>>c)&1)));
                    if(empty_mask(live))break;
                } else {
                    // On the write, reread and later NAND, the second strip
                    // is zero for both all-ones-queue trials and their copies.
                    if(q.pin && side && (c==inputs-1||c==inputs-2))live&=~result;
                    std::memcpy(outputs[c],&result,sizeof(V));
                }
            }
            if(empty_mask(live))continue;
            U masks[lanes];
            std::memcpy(masks,&live,sizeof(V));
            for(int j=0;j<lanes;++j)for(U m=masks[j];m;m&=m-1) {
                int i=__builtin_ctzll(m);
                U value=offset^(base+64*j+i);
                if(!q.paired)return {value,0};
                U word=0;
                for(int c=0;c<cases;c++)word|=((outputs[c][j]>>i)&1)<<c;
                auto hit=seen[1-side].find(q.goal^word);
                if(hit!=seen[1-side].end())return side?Result{hit->second,value}:Result{value,hit->second};
                seen[side].emplace(word,value);
            }
        }
    }
    return {};
}
Result scalar(const Query& q){return find<U>(q);}
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt")))
Result avx2(const Query& q){return find<V256>(q);}
__attribute__((target("avx512f,popcnt")))
Result avx512(const Query& q){return find<V512>(q);}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif
} // namespace

int main(int argc,char**argv) try {
    Options p(argc,argv);
    auto search=select_backend(p.backend,scalar,avx2,avx512);
    Trials trials(p);
    std::mt19937 random(p.seed);
    History primary(p.stride*p.steps),secondary(p.stride*p.steps);
    for(int i=p.n*p.gap;i>=0;--i){
        if(i%p.gap==0)primary.add(trials.values(i/p.gap),'x');
        else primary.fixed(random()&1);
    }
    // Second strip stores an input copy one site after each initially
    // blank probe. Its bit is part of the fixed XOR reader at later times.
    if(p.paired)for(int i=p.n*p.gap+1;i>=0;--i){
        if(i%p.gap==1)secondary.add(trials.values(i/p.gap),'x');
        else if(i%p.gap==0)secondary.fixed(0);
        else secondary.fixed(random()&1);
    }
    for(int k=1;k<=p.steps;k++){
        for(int j=0;j<p.stride-(p.n+1)*p.gap;j++){
            primary.fixed(random()&1);
            if(p.paired)secondary.fixed(random()&1);
        }
        trials.advance();
        for(int slot=p.n;slot>=0;slot--){
            bool pin=(k==1&&slot==p.n)||(k==p.n&&slot==1)||(k==p.n+1&&slot==p.n);
            int end=k*p.stride;
            Query q{trials,primary,secondary,trials.values(slot),random(),
                    p.paired?random():0,end,p.paired,pin};
            auto result=search(q);
            if(result.x==none)throw std::runtime_error("no extension at step "+std::to_string(k)+
                " slot "+std::to_string(slot)+" for this prefix");
            U flip=trials.perturb(k,slot);
            primary.commit(result.x,p.gap,end,flip);
            if(p.paired)secondary.commit(result.y,p.gap,end);
            if(((trials.values(slot)^primary.a[end]^secondary.a[end])&trials.mask)!=0)
                throw std::runtime_error("internal replay disagreement");
            std::cerr<<"step "<<k<<" slot "<<slot<<" at tick "<<end<<" checked\n";
        }
    }
    std::cout<<"{\"n\":"<<p.n<<",\"gap\":"<<p.gap<<",\"stride\":"<<p.stride
        <<",\"steps\":"<<p.steps<<",\"write_tests\":"<<p.tests<<",\"seed\":"<<p.seed
        <<",\"patch\":\""<<primary.patch()<<"\"";
    if(p.paired)std::cout<<",\"second\":\""<<secondary.patch()<<"\"";
    std::cout<<"}\n";
} catch(const std::exception& e) {
    std::cerr<<"queue_synth: "<<e.what()<<'\n';
    return 1;
}
