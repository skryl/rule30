#include<cstdint>
#include<cstdio>
#include<cstdlib>
#include<algorithm>
using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
constexpr I code(int n){n&=7;return ((n&1)<<4)|(n&2)|((n&4)>>2)|4;}
int P;
inline I run(I x){for(int i=0;i<P;++i)x=E(x);return x;}
int cmd(I x,I &next){
 x<<=5;
 I y=run(x|code(0));next=y>>5;
 if((y&12)!=4)return -1;
 int d=0;
 for(int i=0;i<4;i++){
  I z=run(x|code(i));if((z&12)!=4)return -1;
  z^=code(i);
  if(i==0)d|=(z>>4)&1;
  if(i<2)d|=(z&2)<<i;
  d|=(z&1)<<(3+i);
 }
 return d;
}
int main(int argc,char**argv){
 int W=argc>1?atoi(argv[1]):21;
 P=argc>2?atoi(argv[2]):32;
 int count=0,cycles=0,commands[128]={};
 for(I n=0;n<(1ull<<W);++n){
   I u;int d=cmd(n,u);
   if(d<0)continue;
   if(u==n){
     if(commands[d]++==0){printf("d%d n0x%lx\n",d,n);count++;}
   }else if(u>n){
     I v;int e=cmd(u,v);
     if(v==n&&e>=0&&e!=d){
      if(cycles<30)printf("cyc %d %d n0x%lx u0x%lx\n",d,e,n,u);
      cycles++;
     }
   }
 }
 printf("P%d count%d cycles%d\n",P,count,cycles);
}
