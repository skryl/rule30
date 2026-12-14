#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <string>
#include <unordered_set>
#include <vector>
#include <cstdio>
#include <cstdlib>
using namespace std;
constexpr int bits=13, len=1<<bits,mask=len-1,half=len/2;
using Bits=bitset<len>;
using U=uint64_t;
struct S{
 Bits b{};
 U low=0;
 int head() const {return (low&0x5555555555555555ULL?1:0)|(low&0xaaaaaaaaaaaaaaaaULL?2:0);}
 int front() const {return (low&0x1111111111111111ULL?1:0)|(low&0x2222222222222222ULL?2:0)|(low&0x4444444444444444ULL?4:0)|(low&0x8888888888888888ULL?8:0);}
 int three()const {U z=low;z|=z>>32;z|=z>>16;z|=z>>8;return z&255;}
 void add(int x){b.set(x);low|=1ull<<(x&63);}
 S next(int c)const{
   S r;
   for(unsigned x=b._Find_first();x<len;x=b._Find_next(x)){
     int y=((x<<1)^(x|x>>1)^c)&mask;
     r.add(y);if(!(x&half))r.add(y^half);
   }
   return r;
 }
};
struct Node{S x,y;U l=0,r=0;};
int main(int argc,char**argv){
 int maxdep=argc<2?24:atoi(argv[1]);
 Node start;
 for(unsigned x=0;x<len;x++)if((x&15)==3||(x&15)==5||(x&15)==13)start.x.add(x);
 start.y.add(4521);
 vector<Node> work{start};unordered_set<U> seen;
 for(int dep=0;dep<=maxdep;++dep){
  vector<Node> more;
  for(auto&nd:work){
   auto const &x=nd.x, &y=nd.y;
   U hv=hash<Bits>{}(x.b)^ (hash<Bits>{}(y.b)*0x4d595df4d0f33173ULL);
   if(!seen.emplace(hv).second)continue;
   int a=x.head(),b=y.head();
   if((a|b)==3 && a!=3 && b!=3) {
     auto const &x0=(a==1?x:y),&y0=(a==1?y:x);
     bool m=x0.front()==5;
     bool n=y0.three()==34;
     bool o=y0.front()==10;
     if(m&&n&&x0.three()!=20) {
      printf("%s t %d c %llu r %llu inv %d x %02x y %02x sizes %zu %zu\n",
       n?"found":"open",dep,(unsigned long long)nd.l,(unsigned long long)nd.r,a!=1,
       x0.three(),y0.three(),x0.b.count(),y0.b.count());fflush(stdout);
      if(false)return 0;
     }
   }
   for(int c=(dep==0||(a|b)==3);c<2;++c){
     S A=x.next(c),B=y.next(c);
     if((A.b&B.b).none())more.push_back({A,B,nd.l|(U(c)<<dep),nd.r|(U(!c&&a==2)<<dep)});
   }
  }
  fprintf(stderr,"depth %d seen %zu added %zu\n",dep,seen.size(),more.size());
  work.swap(more); if(work.size()>500000 || work.empty())break;
 }
}
