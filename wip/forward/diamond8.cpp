#include <cstdio>
#include <cstdint>
#include <string>
#include <cassert>
#include <bit>
#include <immintrin.h>
using namespace std;using W=uint64_t;using V=__m512i;
struct alignas(64) Bits{
 W b[8]={};
 int six(int j)const{if((j&63)<=58)return (b[j>>6]>>(j&63))&63;return ((b[j>>6]>>(j&63))|(b[(j>>6)+1]<<(64-(j&63))))&63;}
 void put(int j,W x){b[j>>6]|=x<<(j&63);if((j&63)&&j<448)b[(j>>6)+1]|=x>>(64-(j&63));}
 void flip(int j){b[j>>6]^=W(1)<<(j&63);}
 void next(){V a=_mm512_load_si512(b);V v=_mm512_alignr_epi64(_mm512_setzero_si512(),a,1);_mm512_store_si512(b,_mm512_ternarylogic_epi64(a,_mm512_shrdi_epi64(a,v,1),_mm512_shrdi_epi64(a,v,2),0x1e));}
};
int loss[64];
int main(int argc,char **argv){
 for(unsigned i=0;i<64;i++){
 unsigned z=0;
 for(unsigned x=i;x<4096;x+=64){unsigned y=x,a=i;for(int k=0;k<3;k++){y^=(y>>1)|(y>>2);a^=(a>>1)|(a>>2);}z|=a^y;}
 loss[i]=6-countr_zero(z);
 }
 int m,w,o;unsigned long long u;
 while(scanf("%d%d%d%llu",&m,&w,&o,&u)==4) {
 if(w+4>512)continue;
 string word="";Bits base;int adj[32],ac=0;int j=0;
 bool last=false;
 for(W x=u;x>1;x>>=1){
 bool b=x&1;
 if(last&&!b)adj[ac++]=j+9;
 word+=b?'B':'A';base.put(j,b?820045:12365);j+=b?20:14;last=b;
 }
 assert(j==w);
 if(!ac)continue;
 int toggles[32]={};
 for(int h=0;h<ac;h++){
  int p=adj[h],op=0;bool bad=false;
  for(int x=0;x<2&&!bad;x++){
   Bits r=base;r.put(w,8+x);r.flip(p);r.flip(p-3);
   int n=w+4;
   for(int t=0;t<4*m;t++){
    if(n<6){bad=true;break;}
    n-=loss[r.six(n-6)];r.next();r.next();r.next();
   }
   if(n<4||(r.b[0]&14)!=8)bad=true;
   op=2*op+(r.b[0]&1);
  }
  if(!bad){
   if(op!=o)printf("%d %d %d %d %d %s\n",m,w,o,op,p,word.c_str());
   else toggles[h]=1;
  }
 }
 }
}
