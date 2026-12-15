#include <cstdio>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <random>
#include <map>
#include <string>
#include <iostream>
using U=uint64_t;using namespace std;
std::mt19937_64 gen(27);
int k,n,p;
string dataword;
vector<U> clip;
void load(){
 clip.assign(n*p,0);
 for(int r=0;r<n;r++)for(int t=0;t<p;t++){
   U z=0;for(int j=0;j<64;j++)z|=U(dataword[((r+j)%n)+t*n]=='1')<<j;
   clip[r+n*t]=z;
 }
}
inline U H(U x){return x^(x>>1|x>>2);}
int advance(int j,int t,U y,int steps){
 for(int h=0;h<steps;h++){
   U x=y^clip[j+n*t];
   U w=H(x);U a=w^H(clip[j+n*t]);
   int r=a?__builtin_ctzll(a)-2:60;
   if(r<0)y=a<<-r;
   else y=a>>r;
   y|=(gen()&3ull)<<62;
   if(r>0)y|=gen()<<(62-r);
   j=(j+r+n)%n;t=(t+1)%p;
 }
 return j;
}
int solve(int d,int e,U y,int steps,int *phase=nullptr){
 int j=d,t=e,pos=0;
 for(int h=0;h<steps;h++){
   U a=clip[j+n*t];
   U b=H(y^a)^H(a);
   int r=b?__builtin_ctzll(b)-2:60;
   if(r<0) y=b<<(-r);
   else y=b>>r;
   y^=gen()&(~0ull<<(62-max(r,0)));
   j+=r;if(j<0)j+=n;else if(j>=n)j%=n;
   t+=1;if(t==p)t=0;
   pos+=1+r;
   if(phase)phase[h]=pos;
 }
 return pos;
}
int main(int argc,char**argv){
 int T=atoi(argv[1]),R=atoi(argv[2]);bool raw=argc>3;
 while(cin>>k>>n>>p>>dataword){
  load();
  int low=1000000,high=-1000000,ir;U iw;
  map<int,int> cnt;
  for(int j=0;j<R;j++){
    int r=gen()%n;U w=(gen()|1)<<2;int z=solve(r,0,w,T);
    if(z>high){high=z;ir=r;iw=w;}
    low=min(low,z);cnt[z*100/T]++;
  }
  printf("k=%2d n=%3d p=%2d v=%.3f..%.3f w=%016llx r=%d",k,n,p,1.*low/T,1.*high/T,(unsigned long long)iw,ir);
  if(raw) for(auto c:cnt)printf(" %d:%d",c.first,c.second);
  puts("");fflush(stdout);
 }
}
