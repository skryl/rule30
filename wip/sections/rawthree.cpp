#include<cstdint>
#include<cstdio>
#include<cstdlib>
using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
constexpr I code(int n){n&=7;return ((n&1)<<4)|((n&2))|((n&4)>>2)|4;}
int main(int argc,char**argv){
 int W=argc>1?atoi(argv[1]):21;
 int ct[16]={};int most=0;
 for(I n=0;n<(1ull<<W);++n){
   I x=n<<5;
   int delta=-1,j=0;
   for(;j<8;++j){
    I y=x|code(j);
    for(int k=0;k<32;++k)y=E(y);
    if(!j){for(int r=0;r<8;++r)if(y==(x|code(r))){delta=r;break;}if(delta<0)break;}
    else if(y!=(x|code(j+delta)))break;
   }
   if(j>most){printf("best=%d n0x%lx delta=%d\n",j,x|4,delta);most=j;}
   if(j==8){
    if(ct[delta]<1000000)printf("n0x%lx delta=%d\n",x|4,delta);
    ct[delta]++;
   }
 }
 for(int i=0;i<16;++i)printf("delta%d=%d ",i,ct[i]);printf("\n");
}
