#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <bit>
#include <cstdint>
#include <cassert>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
int T=37;U C=114629038077;
struct alignas(64) X {
 U a[80];
 int n;
 void init(U v){ a[0]=v;n=64; for(int i=1;i<80;++i)a[i]=0;}
 void driven(U v){
    int len=(n+63)>>6;
    U w=v&1;
    for(int i=0;i<len;i+=8){
     __m512i b=_mm512_load_si512(a+i);
     __m512i upper=_mm512_loadu_si512(a+i+1);
     __m512i below=_mm512_alignr_epi64(b,_mm512_set1_epi64(w<<63),7);
     w=a[i+7]>>63;
     __m512i y=_mm512_shrdi_epi64(b,upper,1);
     __m512i z=_mm512_shldi_epi64(b,below,1);
     _mm512_store_si512(a+i,_mm512_ternarylogic_epi64(z,b,y,0x1e));
    }
    if(!(len&7)) a[len]=w;
    ++n;
 }
 void shift(){
    int len=(n+63)>>6;
    for(int i=0;i<len;i+=8){
     __m512i b=_mm512_load_si512(a+i);
     __m512i u=_mm512_loadu_si512(a+i+1);
     _mm512_store_si512(a+i,_mm512_shrdi_epi64(b,u,1));
    }
    --n;
 }
 void line(int m,bool open){
    U v=0x1216dd9;
    int len=(n+63)>>6;
    for(int i=0;i<len;++i){
     U t=a[i]>>36;
     a[i]=v|(a[i]<<28);v=t;
    }
    a[len]=v;n+=28;len=(n+63)>>6;
    for(int k=0;k<14;++k){
     for(int i=0;i<len;i+=8){
      __m512i b=_mm512_load_si512(a+i);
      __m512i u=_mm512_loadu_si512(a+i+1);
      auto x=_mm512_shrdi_epi64(b,u,1);
      auto y=_mm512_shrdi_epi64(b,u,2);
      _mm512_store_si512(a+i,_mm512_ternarylogic_epi64(b,x,y,0x1e));
     }
    }
    for(int i=0;i<m;++i){
      for(int j=0;j<10;++j)driven(509>>j);
      shift();
    }
    if(open){
      for(int i=0;i<T;++i)driven(C>>i);
    }else for(int i=0;i<8;++i)driven(213>>i);
 }

 void push(){
   U v=0;
   for(int i=0;i<((n+63)>>6);++i){U t=a[i]>>63; a[i]=(a[i]<<1)|v;v=t;}
   if(!(n&63))a[n>>6]=v;
   ++n;
 }
 int gate(){
   driven(1);push();
   for(int i=0;i<4;++i)driven(11>>i);
   return a[0]&1;
 }
 void resume(int v){
   a[0]=(a[0]&~1ull)|v;
   line(0,false);
   line(29,true);
 }
 int bit(){
   U c=a[0]&7;
   assert((c&3)!=3);
   return c&1 ? !(c&4): !!(c&2);
 }
};
int eval(U x){
 X s;s.init(x);s.line(29,true);
 assert((s.a[0]&1)==(x&1));
 int first=s.bit();
 int f=s.gate();assert(f==first);
 X y=s; s.resume(0); y.resume(1);
 int r=s.bit(),t=y.bit();
 if(f!=((x&1)?t:r))return -1;
 return (r<<1)|(t<<2);
}
int main(int argc,char**argv){
 int m=argc<2?16:atoi(argv[1]),limit=argc<3?2:atoi(argv[2]);
 int size=1<<m;
 vector<int> F(size),G(size),masks;
 int counts[10]={};
 for(int i=0;i<size;++i){
   F[i]=eval(2*i);G[i]=eval(2*i+1);
   counts[(F[i]+2)/2]++;counts[5+(G[i]+2)/2]++;
   if(i&&popcount((unsigned)i)<=limit)masks.push_back(i);
 }
 for(int x:counts)fprintf(stderr,"%d ",x);fprintf(stderr,"\n");
 unsigned long long ans=0; int best=100;
 for(int x=0;x<size;x++){
   if(F[x]!=0)continue;
   for(int a:masks)if(F[x^a]==2){
    for(int b:masks)if(!(a&b)&&F[x^b]==4&&F[x^a^b]==6){
      int free=(size-1)^(a|b);
      for(int p=0;;p=(p-free)&free){
        int rank=popcount((unsigned)p)+popcount((unsigned)a)+popcount((unsigned)b);
        int y=x^p;
        if(rank<=best && G[y]==0&&G[y^a]==2&&G[y^b]==4&&G[y^a^b]==6){
           bool pos=!(x&(a|b));
           if(!pos)rank+=2;
           if(rank<=best){
             best=rank;
             printf("hit %d %d %d %d %d\n",rank,2*x,2*p+1,2*a,2*b);fflush(stdout);
             if(++ans>5000)return 0;
           }
        }
        if(p==free)break;
      }
    }
   }
 }
}
