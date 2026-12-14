#include<cstdint>
#include<cstdio>
#include<vector>
#include<queue>
#include<algorithm>
#include<cstdlib>
using namespace std;
using I=uint64_t;
constexpr int N=1024,A=N/64,C=512;
I stock[101];I base[101][A+2];
int index(int t,int j){return (j+11*t+4040)%101;}
void init(){
 unsigned __int128 z=(unsigned __int128)863665196630573900ull*1000000000000ull+275863889223ull;
 for(int j=0;j<101;++j)for(int k=0;k<64;++k)stock[j]|=I((z>>((j+k)%101))&1)<<k;
 for(int j=0;j<101;++j)for(int i=0;i<=A+1;++i)base[j][i]=stock[index(0,j+i*64-C)];
}
struct Out{int b,t,r; int B()const{return 10*b+9*t;}};
inline Out trial(I a,int q,I right,int T){
 alignas(64) I x[A+2];
 copy(base[q],base[q]+A+2,x);
 for(int i=C/64;i<A+2;i++) x[i]=right;
 x[C/64-1]^=a;
 int l=C-__builtin_popcountll(0)-64;
 for(int t=0;t<=T;++t){
   auto bg=base[index(t,q)];
   int idx=l>>6; I z;
   for(;idx<=C/64&&(z=(x[idx]^bg[idx]))==0;++idx);
   if(idx>C/64)return {0,t,0};
   l=idx*64+__builtin_ctzll(z);
   if(l>C-t/2)return {0,t,0};
   int f=l-C;
   if(index(t,q+f)==93){
     int j=l-3;
     I m=(x[j>>6]>>(j&63))|((j&63)?(x[(j>>6)+1]<<(64-(j&63))):0);
     if((m&31)==17)return {j-C,t,1};
   }
   if(t==T)break;
   if(((l-2)>>6)<(l>>6))x[(l-2)>>6]=bg[(l-2)>>6];
   l-=2;
   int r=C+min(2*(T-t),max(0,t));
   for(int i=(l>>6);i<=r/64;++i){
     I y=x[i],v=x[i+1]; x[i]=y^((y>>1)|(y>>2)|(v<<63)|(v<<62));
   }
 }
 return {0,T,0};
}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):10,T=argc>2?atoi(argv[2]):60;init();
 unsigned hits=0,both=0,swaps=0,found=0;
 for(I a0=1;a0<(1ull<<w);a0+=2)for(int q=0;q<101;q++){
  I a=a0<<(64-w);Out x=trial(a,q,0,T);
  if(!x.r)continue;
  ++hits;
  Out y=trial(a,q,1,T);
  if(!y.r)continue;
  ++both;
  if(x.B()==y.B())continue;
  ++swaps;
  Out u=trial(a,q,~1ull,T),v=trial(a,q,~0ull,T);
  if(!u.r||!v.r||u.B()!=x.B()||v.B()!=y.B())continue;
  u=trial(a,q,1234567890ull,T);v=trial(a,q,1234567891ull,T);
  if(!u.r||!v.r||u.B()!=x.B()||v.B()!=y.B())continue;
  ++found;
  if(found<50000)printf("%d %d %lu %d %d %d %d %d %d\n",w,q,a0,x.b,x.t,x.B(),y.b,y.t,y.B());
 }
 fprintf(stderr,"w%d T%d hits%d both%d swaps%d found%d\n",w,T,hits,both,swaps,found);
}
