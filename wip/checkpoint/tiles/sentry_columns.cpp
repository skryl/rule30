#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <bit>
using B=uint64_t;
constexpr int N=20;
constexpr B L=(1ull<<N)-1;
constexpr B C=0xf197f,D=0x5c100;
B rot(B x){return (x>>1)|((x&1)<<(N-1));}
B rol(B x){return ((x<<1)&L)|(x>>(N-1));}
int maxd;
B cnt[200000],tot;
std::vector<B> path,best;
void rec(int i,B a,B b){
 ++tot;
 ++cnt[i];
 if(i>maxd){
    best=path;maxd=i;
    if(!(maxd&(maxd-1))){printf("i=%d reached in %llu\n",i,(unsigned long long)tot);fflush(stdout);}
 }
 if(tot>50000000)return;
 if(i>100000)return;
 B fixed=(a^rot(b))&~b;
 B p=rol(fixed);
 if(p&~(fixed|b))return;
 fixed|=p;
 if(fixed&b&rot(fixed))return;
 B free=b&~(fixed|rol(fixed)|rot(fixed));
 B m=free;
 while(true){
    B c=m|fixed;
    if(!(c&~(b^rot(c)))){
      path.push_back(c);
      rec(i+1,b,c);
      path.pop_back();
    }
    if(!m)break;
    m=(m-1)&free;
 }
}
int main(){
 for(B b=0;b<=L;++b){
   if(((b^D)&~C)||(b&~(C^rot(b))))continue;
   B n=tot;
   path.push_back(b);
   rec(0,C,b);
   path.pop_back();
   if(tot-n>1)printf("b=%05llx size=%llu maxd=%d\n",(unsigned long long)b,(unsigned long long)(tot-n),maxd);
 }
 printf("maxdepth %d size %llu\n",maxd,(unsigned long long)tot);
 for(auto k:best)printf("%05llx ",(unsigned long long)k);
 printf("\n");
 for(int i=0;i<=maxd;i++)printf("%llu ",(unsigned long long)cnt[i]);
 printf("\n");
}
