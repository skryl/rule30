#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<algorithm>
using namespace std;using I=uint64_t;
int P,W,D;I limit;
inline I E(I x){return x^((x>>1)|(x>>2));}
inline I run(I x){for(int i=0;i<P;++i)x=E(x);return x;}
struct Op{I n;int op;};
Op gate(I z){
  I b=1ull<<D,u=(1ull<<(D+1))-1,f=u^b^3;
  I s=(z<<2);
  s=(s&(b-1))|((s&~(b-1))<<1);
  I t[4]={s,s|2,s|b,s|b|2};
  for(int j=0;j<P;++j)for(auto &x:t)x=E(x);
  int op=0;
  for(int i=0;i<4;++i){
   if((t[i]^s)&f)return {0,-1};
   if((t[i]&2)!=I((i&1)<<1))return {0,-1};
   if((t[i]^t[0])&b && i<2)return {0,-1};
   if(!((t[i]^t[0])&b) && i>=2)return {0,-1};
   op|=(t[i]&1)<<i;
  }
  op|=(!!(t[0]&b))<<4;
  return { ((t[0]>>(D+1))<<(D-2))|((s&f)>>2),op };
}
int main(int argc,char**argv){
 W=argc>1?atoi(argv[1]):20;
 P=argc>2?atoi(argv[2]):8;D=argc>3?atoi(argv[3]):4;
 limit=1ull<<W;
 int hits=0,loops=0,best=0;
 for(I n=1;n<limit;n++){
  I x=n,seq=0;int good=0,changed=0;
  for(int k=0;k<12;k++){
   auto a=gate(x);if(a.op<0)break;
   if(!k)hits++;
   if(__builtin_popcount(a.op&15)&1)good|=1;
   changed|=(a.op>15?1:2);
   seq|=(I(a.op)<<(5*k));x=a.n;
   if(x!=n)continue;
   if(k>=1&&changed==3&&good){
     ++loops;
     if(k>best||loops<=15)printf("P%d d%d n0x%lx L%d seq0x%lx\n",P,D,n,k+1,seq);
     best=max(best,k);
   }
   break;
  }
 }
 printf("P=%d d=%d valid=%d loops=%d max=%d\n",P,D,hits,loops,best+1);fflush(stdout);
}
