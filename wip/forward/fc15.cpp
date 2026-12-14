#define main oldmain
#include "diamond8.cpp"
#undef main
using b=__uint128_t;
constexpr b MASK(int j){return (b(1)<<j)-1;}
constexpr int T=15;
constexpr int dep=2*T+8;
long seen=0,hit=0;
long countN[150];long found=0;int maxN=0;
template<int ticks>
inline int valid(b s,int w) {
  Bits x;
  x.b[0]=0x25949652d9652d96;x.b[1]=0xd9652d9652594965;
  x.b[2]=s;x.b[3]=s>>64;
  int n=128+w;
  for(int t=0;t<ticks;t+=3){
    n-=loss[x.six(n-6)];
    x.next();x.next();x.next();
  }
  if(x.b[0]!=0xc13704dc834dc834)return -1;
  W m=~W(0);
  if(n<128)m>>=128-n;
  if((x.b[1]^0x834dc834dc13704d)&m)return -1;
  if(n>128&&((x.b[2]^0x8c)&MASK(min(8,n-128))))return -1;
  return n>=136;
}
void extend(b a,int w,int i,int j,int flag){
 countN[w]++;
 int ok=0;
 if(!(flag&1)){
  int x=valid<T+12>(a|(b(1)<<i),w);
  if(x<0)return;if(x==1)flag|=1;
 }
 if(!(flag&2)){
  int x=valid<T+24>(a|(b(1)<<j),w);
  if(x<0)return;if(x==1)flag|=2;
 }
 if(!(flag&4)){
  int x=valid<T+36>(a|(b(1)<<i)|(b(1)<<j),w);
  if(x<0)return;if(x==1)flag|=4;
 }
 if(w>maxN){maxN=w;printf("depth %d i=%d j=%d flag=%d seed=%lx:%lx\n",w,i,j,flag,W(a>>64),W(a));fflush(stdout);}
 if(flag!=7){
   if(w>=126)return;
   for(b q=0;q<16;q++)extend(a|(q<<w),w+4,i,j,flag);return;
 }
 printf("found i=%d j=%d w=%d a=%lx:%lx\n",i,j,w,W(a>>64),W(a));fflush(stdout);
 found++;if(found>=10)exit(0);
}
void dfs(b a,int w){
 seen++;
 int o=valid<T>(a,w);
 if(o<0)return;
 if(!o&&w<dep){for(b i=0;i<16;i++)dfs(a|(i<<w),w+4);return;}
 hit++;
 for(int i=w-1;i>=1;i--)if(!(a>>i&1)){
   int x=valid<T+12>(a|(b(1)<<i),w);
   if(x>=0)for(int j=i-1;j>=0;j--)if(!(a>>j&1))extend(a,w,i,j,x);
 }
}
int main(int argc,char**argv){
 for(unsigned i=0;i<64;i++){
 unsigned z=0;
 for(unsigned x=i;x<4096;x+=64){unsigned y=x,a=i;for(int k=0;k<3;k++){y^=(y>>1)|(y>>2);a^=(a>>1)|(a>>2);}z|=a^y;}
 loss[i]=6-countr_zero(z);
 }
 for(int w=2*T-4;w>=2*T-36&&w>=2;w-=4){
   dfs((b(0x25949652)<<56|b(0x59496525949652))&MASK(w),w);
   printf("w=%d seen=%ld hit=%ld\n",w,seen,hit);
   for(int l=20;l<112;l+=2)if(countN[l])printf(" %d:%ld",l,countN[l]);puts("");fflush(stdout);
 }
}
