#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<vector>
#include<algorithm>
using namespace std;using I=uint64_t;
int P,W,D;bool INVERSE=false;
inline I E(I x){return x^((x>>1)|(x>>2));}
inline I run(I x){for(int j=0;j<P;++j)x=E(x);return x;}
int used=0,tests=0,one=0,hits[8]={};
int pos[8];
void search(I hi,I lo,int depth,int gap){
 if(gap>D||depth>5)return;
 bool zero=true,carry=true;
 for(int i=0;i<(1<<depth);++i){
  I d=0;for(int k=0;k<depth;++k)if(i>>k&1)d|=1ull<<(pos[k]+gap);
  if(run((lo|d)<<1)&1)return;
  int c=run((hi|d)<<1)&1;
  zero&=!c;carry&=c==(INVERSE?(i==0):(i+1==(1<<depth)));
  if(!zero&&!carry)return;
 }
 if(zero){
  search(hi<<1,lo<<1,depth,gap+1);search((hi<<1)|1,(lo<<1)|1,depth,gap+1);
 }
 if(carry){
  ++hits[depth+1];
  for(int k=0;k<depth;++k)pos[k]+=gap+1;
  pos[depth]=0;
  if(hits[depth+1]<12||depth>=3){
   printf("P%d d%d hi=0x%lx lo=0x%lx control%d data",P,depth+1,hi<<1,lo<<1,__builtin_ctzll(hi^lo)+1);
   for(int k=0;k<=depth;++k)printf(" %d",pos[k]);printf("\n");
  }
  search(hi<<1,lo<<1,depth+1,0);
  for(int k=0;k<depth;++k)pos[k]-=gap+1;
 }
}
int main(int argc,char**argv){
 W=argc>1?atoi(argv[1]):19;
 P=argc>2?atoi(argv[2]):16;D=argc>3?atoi(argv[3]):12;INVERSE=argc>4?atoi(argv[4]):0;
 for(I z=1;z<(1ull<<W);++z)if(run(z<<1)==((z<<1)|1)){
  used++;
  for(int i=0;i<W;++i){
   I y=z^(1ull<<i);
   if(run(y<<1)!=(y<<1))continue;
   tests++;
   search(z<<1,y<<1,1,0);
  }
 }
 printf("P=%d used=%d tests=%d hits=%d %d %d %d\n",P,used,tests,hits[2],hits[3],hits[4],hits[5]);
}
