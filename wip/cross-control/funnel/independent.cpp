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

struct Score{
 int code,level;
};
Score eval(U x){
 X s;s.init(x);s.line(29,true);
 assert((s.a[0]&1)==(x&1));
 X altSource=s;
 altSource.a[0]^=((x&1)?4:2);
 int first=s.bit();
 int f=s.gate(); assert(f==first);
 X y=s;s.resume(0); y.resume(1);
 int r=s.gate(),t=y.gate();
 if(f!=((x&1)?t:r))return {-1,-1};
 int code=(r<<1)|(t<<2);
 int zalt=altSource.gate();assert(zalt!=f);
 altSource.resume(zalt);if(altSource.bit()!=(zalt?t:r))return {-1,-1};
 X u, v;
 const int goal=f?t:r;
 u=(f?y:s); v=u;
 u.resume(goal);v.resume(!goal);
 if(u.bit()!=(goal?t:r))return {code,2};
 if(v.bit()!=(!goal?t:r))return {code,3};
 X z=(f?s:y);
 const int alt=f?r:t;
 u=z;v=z;
 u.resume(alt);v.resume(!alt);
 if(u.bit()!=(alt?t:r))return {code,4};
 if(v.bit()!=(!alt?t:r))return {code,5};
 return {code,6};
}
int main(int argc,char**argv){
 int m=argc<2?16:atoi(argv[1]),limit=argc<3?3:atoi(argv[2]);
 int size=1<<m;
 vector<int> F(size),G(size),L(size),M(size),masks;
 for(int i=0;i<size;++i){
   auto f=eval(2*i),g=eval(2*i+1);
   F[i]=f.code;G[i]=g.code;L[i]=f.level;M[i]=g.level;
   if(i&&popcount((unsigned)i)<=limit)masks.push_back(i);
 }
 for(int level=6;level>=2;--level){
   vector<int> starts,ends;
   for(int x=0;x<size;++x){
    if(F[x]==0&&L[x]>=level)starts.push_back(x);
    if(G[x]==0&&M[x]>=level)ends.push_back(x);
   }
   fprintf(stderr,"level %d starts %zu ends %zu\n",level,starts.size(),ends.size());
   unsigned long long ans=0;int best=100;
   for(int x:starts)for(int b:masks)if(F[x^b]==4&&L[x^b]>=level){
    for(int a:masks)if(!(a&b)&&F[x^a]==2&&F[x^a^b]==6&&L[x^a]>=level&&L[x^a^b]>=level){
      for(int y:ends){
        int p=x^y;
        if((a|b)&p)continue;
        if(G[y^a]==2&&G[y^b]==4&&G[y^a^b]==6&&M[y^a]>=level&&M[y^b]>=level&&M[y^a^b]>=level){
            int rank=popcount((unsigned)p)+popcount((unsigned)a)+popcount((unsigned)b);
            if(!(a&~x))rank+=5;
            if(!(b&~x))rank+=5;
            if(!((a|b)&x))rank--;
            if(rank<best || ans<100000){
              best=min(rank,best);
              printf("hit %d %d %d %d %d %d\n",level,rank,2*x,2*p+1,2*a,2*b);fflush(stdout);
            }
            ++ans;
        }
      }
    }
   }
   if(ans){fprintf(stderr,"found %llu best %d\n",ans,best);break;}
 }
}
