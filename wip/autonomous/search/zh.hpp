#include "qc.hpp"
const int D[16]={50,50,47,48,53,54,52,52,54,56,55,51,56,52,52,54};
const U H[16]={0x20c0480073757,0x3beb3397c353f,0x50fc80073757,0x979b397c353f,0x152c0480073757,0x286eb3397c353f,0xa90fc80073757,0x2779b397c353f,0x392c0480073757,0x366eb3397c353f,0x5490fc80073757,0x5779b397c353f,0xffac0480073757,0x26eb3397c353f,0x890fc80073757,0x20779b397c353f};
inline int tag(U x){int j=hit(x,1);if(j<0)return -1;for(int i=j;i<16;i+=4)if((x^H[i])%(1ULL<<D[i])==0)return i;return -1;}
inline int adj(int s,int k){return s<8?(s&4)|((s+k)&3):8|((s+k)&7);}
template<class I> inline int arriveA(I x,int maxd) {
 for(int i=0;i<=maxd;i++){
  int h=hit(x,1);if(h>=0)return ((h-i)&3)|(i<<2);
  if(i==maxd)break;x=M(x);
 }return -1;
}
template<class I> inline int arriveH(I x,int maxd) {
 for(int i=0;i<=maxd;i++){
  int h=tag(x);if(h>=0)return adj(h,-i)|(i<<4);
  if(i==maxd)break;x=M(x);
 }return -1;
}
