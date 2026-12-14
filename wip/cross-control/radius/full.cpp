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
 void line(int m){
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
    for(int i=0;i<8;++i)driven(213>>i);
 }
 void up(int radius){line(14*(radius+1));}
 void down(int radius){for(int i=0;i<radius;++i)line(0);}
 void visit(int n,int r){down(n);up(r);}
 int gate(int r){driven(1);down(r);return a[0]&1;}
 int inspect(int n,int r){up(n);visit(n,r);return a[0]&3;}
};
int evaluate(U x){
 X t;t.init(x);
 int u=t.inspect(1,2);
 assert((u&1)==(x&1));
 int s=t.gate(2);
 assert((s==1)==(u==0));
 t.up(3);
 assert((t.a[0]&1)==s);
 X y=t; y.a[0]&=~1ull;
 y.visit(3,4);
 int a=y.a[0]>>1&1;
 t.a[0]|=1;t.visit(3,4); assert((t.a[0]&1)==1);
 int e=t.gate(4); assert(e==0);
 int b=t.inspect(1,2)>>1&1;
 return s+2*a+4*b;
}
int main(int argc,char**argv){
 int m=argc<2 ? 15:atoi(argv[1]);
 int start=argc<3 ? 0:atoi(argv[2]);
 vector<int> f(1<<m);
 mt19937_64 gen(234);
 vector<int> masks;
 for(int k=1;k<(1<<m);++k) if(popcount((unsigned)k)<=3)masks.push_back(k);
 for(int i=0;i<1;i++){
  U bg=gen()&~((2ULL<<m)-1); if(i==0)bg=0;
  if(i<start)continue;
  for(int x=0;x<(1<<m);++x){
   int u=evaluate(bg+2*x),v=evaluate(bg+2*x+1);
   f[x]=((u&6)==(v&6)) ? u:-1;
  }
  fprintf(stderr,"block %d bg %llu\n",i,(unsigned long long)bg);
  for(int x=0;x<(1<<m);++x){
   if(f[x]!=0)continue;
   for(int a:masks)if(f[x^a]==2){
    for(int b:masks)if(!(a&b)&&f[x^b]==4&&f[x^a^b]==6){
     for(int s:masks)if(!((a|b)&s)&&f[x^s]==1&&f[x^s^a]==3&&f[x^s^b]==5&&f[x^s^a^b]==7){
      printf("found %llu %u %u %u\n",(unsigned long long)(bg+2*x),2*s,2*a,2*b);fflush(stdout);
     }
    }
   }
  }
 }
}
