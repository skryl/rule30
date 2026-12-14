#include "q4lib.h"
int cfg=0;
int decode(int z){int r=0;for(;z;z>>=4)r|=z&15;return r;}
int found[65536],seen[65536];
long long nodes=0,hit=0,safe=0;int tail=0;
void check(int n,L c,L q,int t){
 A T=roots;int z=0;
 for(int d=0;d<4;d++){
  int v=d^2; if(!run(T[v],n,c,q))return;
  int w=classify(T[v],t);if(!w)return;
  z|=w<<(4*v);
 }
 ++safe;if(++found[z]>5)return;
 printf("valid n%d c%llu q%llu t%d %04x",n,(unsigned long long)c,(unsigned long long)q,t,z);
 for(auto&S:T)printf(" %lu",S.size());puts("");fflush(stdout);
}
constexpr int D=5;
using R=array<U,D*4>;
void searchAll(int n,int limit,L c,L q,const R&u){
 nodes++;
 for(int t=0;t<4;t++){
  int z=0;
  for(int i=0;i<4*D;i++){
   int y=K[t][u[i]];if(!y){z=0;break;}
   z|=1<<(4*(i/D)+y-1);
  }
  if(!z)continue;
  int a=decode(z);
  if(!cfg&&__builtin_popcount(a)<3)continue;
  if(cfg==2&&__builtin_popcount(a)<2)continue;
  if(cfg==3&&!(a&12))continue;
  ++hit;if(++seen[z]<=1)fprintf(stderr,"sample n%d c%llu q%llu t%d %04x\n",n,(unsigned long long)c,(unsigned long long)q,t,z);
  if(seen[z]<=500)check(n,c,q,t);
 }
 if(n==limit)return;
 for(U b=0;b<=1;b++){
  R v;
  int k=b?0:(u[0]&1);bool ok=true;
  for(int i=0;i<4*D;i++){
   if(!b&&((u[i]&1)!=k)){ok=false;break;}
   v[i]=tick(u[i],b); if(!(u[i]&H)&&((unsigned(n*325187u+i*11u+u[i])*237978493u)>>31))v[i]^=H;
  }
  if(ok)searchAll(n+1,limit,c|(L(b)<<n),q|(L(k)<<n),v);
 }
}
int main(int argc,char**argv){
 load();int limit=atoi(argv[1]);cfg=atoi(argv[2]);R a;for(int i=0;i<D*4;i++)a[i]=roots[i/D][(i%D)*roots[i/D].size()/D];
 searchAll(0,limit,0,0,a);
 fprintf(stderr,"end %lld candidates %lld safe %lld\n",nodes,hit,safe);
}
