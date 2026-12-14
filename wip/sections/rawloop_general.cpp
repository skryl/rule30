#include<cstdio>
#include<cstdint>
#include<algorithm>
#include<cstdlib>
using namespace std;using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):18;
 int maxp=argc>2?atoi(argv[2]):32;
 int count=0;
 for(I n=1;n<(1ull<<w);++n){
  // Fixed upper context n, unknown spacing from A to B
  I x=n;
  for(int p=1;p<=maxp;++p){
   x=E(x);
   if(x!=n)continue;
   I y=n<<1;for(int j=0;j<p;j++)y=E(y);
   if(y!=((n<<1)|1))continue;
   for(int d=2;d<=12;++d)for(I a=0;a<(1ull<<(d-2));++a){
    I t=(n<<(d+1))|(a<<2), b=1ull<<d;
    I v[4]={t,t|2,t|b,t|b|2};
    for(int j=0;j<p;++j)for(auto &z:v)z=E(z);
    for(int i=0;i<4;++i)v[i]^=t|(i&1?2:0)|(i<2?b:0);
    if((v[0]|v[1]|v[2]|v[3])>1)continue;
    int wt=v[0]+v[1]+v[2]+v[3];if(!(wt&1))continue;
    printf("n=%lu P=%d d=%d a=%lu bits=%lu%lu%lu%lu\n",n,p,d,a,v[0],v[1],v[2],v[3]);fflush(stdout);
    if(++count>250)return 0;
   }
  }
 }
}
