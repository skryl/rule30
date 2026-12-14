#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<vector>
using namespace std;using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
inline int good(I n,int p){
 I t=(n<<5)|4;
 I y[4]={t,t|2,t|16,t|18};
 for(int j=0;j<p;++j)for(auto &v:y)v=E(v);
 for(int i=0;i<4;++i)y[i]^=t|(i&1?2:0)|(i>1?16:0)|(i==3?1:0);
 if(y[0]==y[1]&&y[1]==y[2]&&y[2]==y[3]&&(y[0]==0||y[0]==16))return y[0]>0;
 return -1;
}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):21;
 int p=argc>2?atoi(argv[2]):32;
 vector<I> lo,hi;
 int one=0,two=0;
 for(I n=1;n<(1ull<<w);++n){
  int k=good(n,p);if(k<0)continue;
  (k?hi:lo).push_back(n);
  if(!k)continue;
  for(int i=0;i<w;++i){
   if(good(n^(1ull<<i),p)!=0)continue;
   printf("one n=%lu P=%d i=%d\n",n,p,i);++one;
   for(int j=i+1;j<w;++j){
    if(good(n^(1ull<<j),p)!=0||good(n^(1ull<<i)^(1ull<<j),p)!=0)continue;
    printf("two n=%lu P=%d i=%d j=%d\n",n,p,i,j);++two;
   }
  }
 }
 int db=128;I a=0,b=0;
 for(I i:lo)for(I j:hi){ int d=__builtin_popcountll(i^j);if(d<db)db=d,a=i,b=j;}
 printf("p=%d w=%d low=%lu high=%lu nearest=%d,%lu,%lu one=%d two=%d\n",p,w,lo.size(),hi.size(),db,a,b,one,two);
}
