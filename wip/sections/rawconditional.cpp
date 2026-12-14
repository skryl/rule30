#include<cstdio>
#include<cstdint>
#include<algorithm>
#include<cstdlib>
#include<vector>
using namespace std;using I=uint64_t;
int P,W,D;
inline I E(I x){return x^((x>>1)|(x>>2));}
inline I run(I x){for(int j=0;j<P;++j)x=E(x);return x;}
int used=0,tests=0,one=0,equalfit=0;
I counter=0;
void search(I hi,I lo,int gap,int a){
 // test a guard, or an A raw independent
 if(gap>D)return;
 I inputs[4]={hi,hi|(1ull<<gap),lo,lo|(1ull<<gap)};
 int masks[4]={},common=0;
 for(int i=0;i<4;i++){
   int f=run(inputs[i]<<1)&1;
   common|=(f<<i);
 }
 if(!common){
  for(int i=0;i<4;i++)masks[i]=(run(inputs[i]<<2)&1)|((run((inputs[i]<<2)|2)&1)<<1);
  int high=masks[0]|(masks[1]<<2),low=masks[2]|(masks[3]<<2);
  if(__builtin_popcount(high)&1){
   ++one;
   if(high==low||one<=12){
    if(high==low)++equalfit;
    if(equalfit<80)printf("P%d hi=0x%lx lo=0x%lx A1 B%d high%01x low%01x\n",P,hi<<2,lo<<2,gap+2,high,low);
   }
  }
  search(hi<<1,lo<<1,gap+1,a);
  search((hi<<1)|1,(lo<<1)|1,gap+1,a);
 }
}
int main(int argc,char**argv){
 W=argc>1?atoi(argv[1]):19;
 P=argc>2?atoi(argv[2]):16;D=argc>3?atoi(argv[3]):16;
 for(I z=1;z<(1ull<<W);++z)if(run(z<<1)==((z<<1)|1)){
  used++;
  for(int i=0;i<W;++i){
   I y=z^(1ull<<i);
   if(run(y<<1)!=(y<<1))continue;
   tests++;
   search(z<<1,y<<1,0,0);
  }
 }
 printf("P=%d used=%d tests=%d hits=%d equal=%d\n",P,used,tests,one,equalfit);
}
