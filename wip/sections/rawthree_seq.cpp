#include<cstdint>
#include<cstdio>
#include<cstdlib>
using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
constexpr I code(int n){n&=7;return ((n&1)<<4)|((n&2))|((n&4)>>2)|4;}
int P;
inline I run(I x){for(int i=0;i<P;++i)x=E(x);return x;}
int cmd(I x,I &next){
 x<<=5;
 I y=run(x|code(0));next=y>>5;
 if((y&12)!=4)return -1;
 int d=((y>>4)&1)|(y&2)|((y&1)<<2);
 for(int i=1;i<8;i++)if((run(x|code(i))&31)!=code(i+d))return -1;
 return d;
}
int main(int argc,char**argv){
 int W=argc>1?atoi(argv[1]):21;
 P=argc>2?atoi(argv[2]):32;
 int ct=0,best=0,h=0;
 for(I n=1;n<(1ull<<W);++n){
   I x=n,seq=0;int first=-1,same=true;
   for(int j=0;j<16;++j){
    I u;int delta=cmd(x,u);
    if(delta<0)break;
    if(j==0){first=delta;ct++;}else if(first!=delta)same=false;
    seq|=I(delta)<<(3*j);x=u;
    if(!same&&(j+1>best||x==n)){
      printf("P%d n0x%lx len%d seq0x%lx cycle%d\n",P,n,j+1,seq,x==n);fflush(stdout);best=j+1;
      if(x==n&&++h>=30)return 0;
    }
    if(x==n)break;
   }
 }
 printf("P=%d total%d best%d loops%d\n",P,ct,best,h);
}
