#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;using U=uint32_t;using Q=uint64_t;
constexpr int A=8,N=80;
struct Data{U x[A];Q d[A];};
struct Hit{Q q;U pattern;int power,k;};
int found=0,seen=0;U seed=1934337033;
void test(Q p,int n){
 int zeros=0;
 for(int i=1;i<n;i++)if(((p>>i)|(p<<(n-i)))<p){} // rotations checked separately
 alignas(64) U x[A],X[N][A];alignas(64)Q q[A];
 for(int j=0;j<A;j++){x[j]=seed=(seed*1664525U+1013904223U);q[j]=0;}
 U high[A];for(int j=0;j<A;j++)high[j]=x[j];int W=108;
 for(int i=0;i<W+N;i++){
  for(int t=0;t<n;t++){
   U z=(p>>t)&1;
   for(int j=0;j<A;j++){
    high[j]=high[j]*1664525U+1013904223U; x[j]=(((x[j]<<1)|z)^(x[j]|(x[j]>>1)))^(high[j]&0x80000000U);
   }
  }
  if(i>=W)for(int j=0;j<A;j++)X[i-W][j]=x[j];
 }
 bool test=false;
 for(int j=0;j<A;j++){
  U noise=0;for(int i=1;i<N;i++)noise|=X[i][j]^X[0][j];
  for(int m=2;m<=9;m++){
   if(!(noise&0xfffff))break;
   U variance=0;
   for(int i=m;i<N;i++)variance|=X[i][j]^X[i-m][j];
   if((variance&-variance)>(noise&-noise)||!variance){
    if(m>=3)test=true;
    break;
   }
  }
 }
 if(!test)return;
 seen++;
 // Check the clock and the number of distinct states on the repeat.
 for(int j=0;j<A;j++){
  Q pin=0;bool ok=true;U M=0;
  for(int i=0;i<N;i++){
   U a=X[i][j];Q now=0;
   for(int t=0;t<n;t++){
    U z=(p>>t)&1;
    if(!z&&a&1)now|=1ULL<<t;
    a=((a<<1)|z)^(a|a>>1);
   }
   if(i&&pin!=now){ok=false;break;}
   pin=now;
  }
  if(!ok)continue;
  U noise=0;for(int i=1;i<N;i++)noise|=X[i][j]^X[0][j];
  for(int m=2;m<=9;m++){
   U variance=0;for(int i=m;i<N;i++)variance|=X[i][j]^X[i-m][j];
   if(!variance||(variance&-variance)>(noise&-noise)){
    if(m>=3){
     found++;printf("%d %llu %llu %d %d ",n,(unsigned long long)p,(unsigned long long)pin,m,variance?__builtin_ctz(variance):32);
     for(int i=0;i<m;i++)printf("%08x ",X[i][j]);puts("");fflush(stdout);return;
    }
    break;
   }
  }
 }
}
long long trials=0;
void gen(int n,Q x,int t,int d){
 if(!d){
  Q m=(1ULL<<n)-1;Q c=m^x;
  Q y=c;for(int i=1;i<n;i++){y=((y>>1)|((y&1)<<(n-1)));if(y<=c)return;}
  test(c,n);trials++;return;
 }
 for(int i=t;i<n-1;i++)gen(n,x|(1ULL<<i),i+1,d-1);
}
int main(int argc,char**argv){
 int R=atoi(argv[1]),K=atoi(argv[2]);for(int n=argc>3?atoi(argv[3]):3;n<=R;n++){
  for(int d=1;d<=K;d++)gen(n,1ULL<<(n-1),0,d-1);
  fprintf(stderr,"%d trials=%lld pre=%d hits=%d\n",n,trials,seen,found);
 }
}
