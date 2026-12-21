#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <bit>
using U=uint32_t;
void run(int n){
 U N=1u<<n,m=N-1;
 auto rot=[=](U x,int k){return (x<<k|x>>(n-k))&m;};
 auto next=[=](U x){return x^(rot(x,1)|rot(x,2));};
 // classify already completed orbits and the active exploration
 std::vector<unsigned char> vis(N);
 long long cyc=0,cnt=0,even=0,hit=0;
 for(U x=0;x<N;++x)if(!vis[x]){
  U y=x;
  while(!vis[y]){vis[y]=1;y=next(y);}
  if(vis[y]==1){
   U z=next(y),p=1;
   while(z!=y){p++;z=next(z);}
   cyc++;cnt+=p;
   if(!(p&1)){
    ++even;U a=y,b=y;
    for(U j=0;j<p/2;j++)b=next(b);
    U mask=m;
    for(U j=0;j<p/2&&mask;j++){
     U d=a^b;
     mask&=~(d|(~a&rot(d,1)));
     a=next(a);b=next(b);
    }
    if(mask){
     if(hit<2)printf("HIT n=%d p=%u y=0x%x mask=%x\n",n,p,y,mask);
     ++hit;
    }
   }
  }
  y=x;
  while(vis[y]==1){vis[y]=2;y=next(y);}
 }
 printf("n=%d orbits=%lld vertices=%lld even=%lld H=%lld\n",n,cyc,cnt,even,hit);fflush(stdout);
}
int main(int argc,char**argv){
 if(argc!=2 || atoi(argv[1])<2 || atoi(argv[1])>29)return 2;
 for(int n=2;n<=atoi(argv[1]);n++)run(n);}
