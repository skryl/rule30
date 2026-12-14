#include<cstdio>
#include<cstdint>
#include<cstdlib>
using namespace std;using I=uint64_t;
int P,W;
inline I E(I x){return x^((x>>1)|(x>>2));}
inline I run(I x){for(int j=0;j<P;j++)x=E(x);return x;}
int gate(I z,I&next){
 I t=(z<<5)|4;
 I y[4]={t,t|2,t|16,t|18};
 for(int j=0;j<P;++j)for(auto&v:y)v=E(v);
 next=y[0]>>5;
 I expected=(next<<5)|4;
 I c=y[0]^expected;
 if(c!=0&&c!=16)return -1;
 if(y[1]!=(expected|2|c)||y[2]!=((expected|16)^c)||y[3]!=((expected|18)^c^(c>>4)))return -1;
 return c>0;
}
int main(int argc,char**argv){
 W=argc>1?atoi(argv[1]):20;P=argc>2?atoi(argv[2]):32;
 int best=0,loops=0,g[2]={};
 for(I n=1;n<(1ull<<W);++n){
  I x=n,seq=0;
  int count=0;
  for(int k=0;k<62;++k){
   I nxt;int c=gate(x,nxt);
   if(c<0)break;
   if(!k)g[c]++;
   seq|=I(c)<<k;x=nxt;
   if(k>=1&&seq!=0&&seq!=(2ull<<k)-1){
    if(k>best||x==n){
     printf("P%d n0x%lx L%d seq0x%lx cycle%d\n",P,n,k+1,seq,x==n);fflush(stdout);
     if(x==n)loops++;
     if(k>best)best=k;
    }
   }
   if(x==n)break;
  }
 }
 printf("P=%d good0=%d good1=%d best=%d cycles=%d\n",P,g[0],g[1],best,loops);
}
