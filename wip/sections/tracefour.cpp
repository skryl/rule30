#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<algorithm>
#include<array>
#include<vector>
#include<immintrin.h>
using namespace std;
using I=uint64_t;
template<int T>struct Bits{
 array<I,T> a;
 Bits operator|(const Bits&r)const{Bits u;for(int i=0;i<T;++i)u.a[i]=a[i]|r.a[i];return u;}
 Bits operator~()const{Bits u;for(int i=0;i<T;++i)u.a[i]=~a[i];return u;}
 bool operator==(const Bits&r)const{return a==r.a;}
};
template<int T>Bits<T> prefix(Bits<T> x,int start,bool&par){
 Bits<T> t;I c=-I(start);
 for(int i=0;i<T;++i){
  I v=(I)_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_set1_epi64x(-1),_mm_cvtsi64_si128(x.a[i]),0));
  t.a[i]=(v<<1)^c;c^=-I(v>>63);
 }
 par=c!=0;
 return t;
}
template<int T>inline int parity(Bits<T>x){I r=0;for(auto a:x.a)r^=a;return __builtin_parityll(r);}
template<int T>int operation(Bits<T>x,Bits<T>o){
 int act=0;
 for(int b=0;b<=1;++b){
  bool par;
  auto y=prefix(o,b,par);if(!b)act=par;
  auto f=prefix(y|x,0,par);if(par)return -1;
  auto g=prefix(f|y,1,par);if(!par)return -1;
  auto a=prefix(g|f,0,par);act|=int(par)<<(1+b);
  act|=parity(a|g)<<(3+b);
  act|=parity((~a)|g)<<(5+b);
 }
 return act;
}
template<int T>int first(Bits<T*2>x,Bits<T*2>o,int h){
 Bits<T>y,p;for(int j=0;j<T;++j){y.a[j]=x.a[h*T+j];p.a[j]=o.a[h*T+j];}
 return operation(y,p);
}
long counts[512]={},rare[512]={},counter=0;
int coverage[2][128][128]={},pairs=0,singles=0;I firstWord[2][128][128]={};
int maxd=54;long limit=40000000;
template<int T>void explore(Bits<T>x,Bits<T>o,int d,I w){
 if(d>maxd||counter>=limit||pairs==32768)return;
 ++counter;++counts[d];
 bool par;auto y=prefix(o,0,par);
 int a=operation(y,y|x);
 if(a>=0){
  int b=operation(~y,(~y)|x);
  if(b>=0){
   ++rare[d];
   if(!coverage[par][a][b]){
    pairs++;if(par)++singles;firstWord[par][a][b]=w;
   }
   coverage[par][a][b]++;
  }
 }
 if(!par){
  if(d)explore<T>(y,y|x,d+1,w<<1);
  explore<T>(~y,(~y)|x,d+1,(w<<1)|1);
 }
}
int main(int argc,char**argv){
 int k=argc>1?atoi(argv[1]):1;
 maxd=argc>2?atoi(argv[2]):48;
 limit=argc>3?atol(argv[3]):40000000;
 if(k==1)explore<1>({}, {},0,0);
 if(k==2)explore<2>({}, {},0,0);
 if(k==4)explore<4>({}, {},0,0);
 if(k==8)explore<8>({}, {},0,0);
 if(k==16)explore<16>({}, {},0,0);
 for(int i=0;i<=maxd;i++)printf("depth%d %ld %ld\n",i,counts[i],rare[i]);
 printf("count%ld pairs%d toggle%d\n",counter,pairs,singles);
 for(int t=0;t<2;++t)for(int i=0;i<128;++i)for(int j=0;j<128;++j)if(coverage[t][i][j])printf("%d %d %d 0x%lx %d\n",t,i,j,firstWord[t][i][j],coverage[t][i][j]);
}
