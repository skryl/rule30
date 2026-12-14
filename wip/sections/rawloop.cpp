#include<cstdio>
#include<cstdint>
#include<algorithm>
#include<cstdlib>
using namespace std;using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):16;
 int maxp=argc>2?atoi(argv[2]):32;
 int count=0;
 for(I n=1;n<(1ull<<w);++n){
  // start with C=0, A=0, 1,0, B=0, arbitrary
  I y[4]={4|(n<<5),6|(n<<5),20|(n<<5),22|(n<<5)};
  for(int p=1;p<=maxp;++p){
   for(auto &v:y)v=E(v);
   if(y[0]!=((n<<5)|20))continue;
   if(y[1]!=((n<<5)|22))continue;
   if(y[2]!=((n<<5)|4))continue;
   if(y[3]!=((n<<5)|7))continue;
   printf("n=%lu P=%d\n",n,p);fflush(stdout);
   if(++count>250)return 0;
  }
 }
}
