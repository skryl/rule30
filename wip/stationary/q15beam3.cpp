#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int L=128;
using W=array<U,L>;
U cmd[108];mt19937_64 rng;
inline U mix64(U z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
int gate(const W&x,int k,U&finger){
 W z;int tlim=49+108*(k-1);int m=(tlim+64+9+128)/64; if(m>L)m=L;
 memcpy(z.data(),x.data(),sizeof(U)*m);z[m]=0;
 for(int j=1;j<=k;j++){
  for(int t=(j==1?-30:-89);t<19;t++){
   U in=cmd[t<0?t+(j==1?54:108):t];
   for(int i=0;i<m;i++){U a=z[i];z[i]=((a<<1)|in)^(a|(a>>1)|(z[i+1]<<63));in=a>>63;}
  }
  if(z[0]&512)return j-1;
  m=max(3,m-1);
 }
 finger=mix64(z[0]&0xffffffffffffULL);return k;
}
void show(W x){
 int j=L-1;while(j&&x[j]==0)j--;
 printf("0x%llx",(long long)x[j--]);while(j>=0)printf("%016llx",(long long)x[j--]);puts("");fflush(stdout);
}
W mutate(const W&u,int k,int&b){
 W y=u;int mean=26*k+14;signed spread=25+4*k;
 int j=max(16,int(mean+normal_distribution<double>(0,spread)(rng)));
 int len=(rng()%5==1)?1:int(rng()%112+1);b=len==1?j:-1;
 for(int i=0;i<len;i++)if(!i||(rng()&1))y[(i+j)/64]^=1ULL<<((i+j)%64);
 return y;
}
int main(int argc,char**argv){
 int K=atoi(argv[1]),N=atoi(argv[2]);rng.seed(atoi(argv[3]));
 for(int i=0;i<108;i++)cmd[i]=((i<54?0x2ffadff5bff09dULL:0x2ffadff5e69965ULL)>>(i%54))&1;
 vector<W> A(N*18);for(auto &x:A){x[0]=(rng()&~65535ULL)|39592ULL;x[1]=rng();}
 for(int k=1;k<=K;k++){
  vector<W>B;
  unordered_set<U> seen;
  int trials=0,pass=0,hits=0;
  shuffle(A.begin(),A.end(),rng);
  for(int j=0;j<max(N*70,int(A.size())*12)&&B.size()<N;j++){
   int b=-1;U f;
   W&x=A[j%A.size()];
   W y=j<A.size()?x:mutate(x,k-1,b);trials++;
   int n=gate(y,k,f);
   if(n==k-1)pass++;
   if(n<k)continue;
   if(!seen.insert(f).second)continue;
   B.push_back(y);
   if(b>=0&&hits<1&&gate(x,k,f)==k-1){
    printf("pair %d %d ",k,b);show(y);hits++;
   }
  }
  fprintf(stderr,"%d K=%lu trials=%d near=%d\n",k,B.size(),trials,pass);
  if(B.empty())break;
  printf("word %d ",k);show(B[0]);A.swap(B);
 }
}
