#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
constexpr int B=0xabf1de4,C=958;
constexpr int limit=49000;
static bool done[8192];
static int good[]={164,420,676,1188,1700,2212,2724,3236,3748,4260,4516,4772,5284,5796,6052,6308,6564,6820,7332,7844,8100};
static bool valid(U z){switch(z%16){case 1:case 2:case 6:case 9:case 10:case 14:return true;default:return false;}}
static bool armed(U z){return z%128==89 || z%256==57;}
struct Result {int first=-1, tail=-1;int gate=-1,other=-1;bool operator!()const{return tail<0;}};
int T=3136;
Result replay(U z,int n,bool v,bool flip,int prev=-1){
 alignas(64) U x[limit/64+64]={};
 U y=((v?0x4602f3ull:0x460278ull)<<n)|z;x[0]=(y<<28)|B;x[1]=y>>36;
 Result r;
 for(int t=0;t<limit;t++){
  int c=(C>>(t%10))&1;
  if(!c && (x[0]&1)){r.tail=t;return r;}
  if(t%10==0 && done[x[0]&8191]){r.tail=0;return r;}
  if(t%20==0){
    int w=(x[0]>>28)%256;
    if(t==prev)r.other=w;
    if(r.first<0){
      if((x[0]%(1<<28))!=B || !valid(w)){printf("wrong %x/%x at %d\n",int(x[0]),w,t);abort();}
      if(armed(w)){
        r.first=t;r.gate=w;
        if(t<0)return r;
      }
    }
  }
  if(flip && t==T){int k=t+n+28;x[k/64]^=U(1)<<(k%64);}
  auto last=_mm512_set1_epi64(U(c)<<63);
  for(int i=0;i<=(t+n+52)/64;i+=8){
    auto a=_mm512_load_si512(x+i);
    auto b=_mm512_loadu_si512(x+i+1);
    auto d=_mm512_alignr_epi64(a,last,7);
    auto left=_mm512_shldi_epi64(a,d,1);
    auto right=_mm512_shrdi_epi64(a,b,1);
    auto out=_mm512_xor_si512(left,_mm512_or_si512(a,right));
    _mm512_store_si512(x+i,out);
    last=a;
  }
 }
 return r;
}
int main(int argc,char**argv){
 for(auto w:good)done[w]=true;
 int pass=0,comp=0,top=0,best=INT32_MAX;
 if(argc>3)T=atoi(argv[3]);
 for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++){
  for(U u=0;u<(1ull<<n);u++)if(valid(u)){
   Result a=replay(u,n,1,0);
   if(!a||a.first<T*3)continue;
   pass++;
   Result b=replay(u,n,1,1,a.first);
   if(!b||b.first<=a.first||bool(a.tail)==bool(b.tail))continue;
   Result c=replay(u,n,0,0,a.first);
   if(!c||bool(c.tail)==bool(a.tail))continue;
   comp++;
   int score=1+int((a.gate^b.other)&16?4:0)+int(a.tail>0)+int((a.gate^b.other)==16?20:0)+int(!((a.gate^b.other)&111)?10:0);
   if(score>=top || a.first<best || score>=16){
    printf("n=%d u=%lx a=%d/%x/%d b=%d/%x/%d/%x c=%d/%x/%d score=%d\n",n,u,a.first,a.gate,a.tail,b.first,b.gate,b.tail,b.other,c.first,c.gate,c.tail,score);fflush(stdout);
    top=max(top,score);best=min(best,a.first);
   }
  }
  fprintf(stderr,"n=%d pass=%d comp=%d top=%d best=%d\n",n,pass,comp,top,best);
 }
}
