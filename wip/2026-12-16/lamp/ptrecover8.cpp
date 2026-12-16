#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;
using U=uint64_t;
using V=__m512i;
inline U evo(U x,int n){while(n--)x^=(x>>1)|(x>>2);return x;}
vector<int> safe(){
 vector<int>a;
 for(int x=0;x<1<<19;x++){
  bool ok=true;
  for(int i=0;i<2&&ok;i++)for(int j=1;j<128;j++)if(((evo((x<<1)|i,10)^evo((x<<1)|i|(j<<20),10))&127)){ok=false;break;}
  if(ok)a.push_back(x);
 }
 return a;
}
inline V sr(V a,V b,int n){
 if(n==1)return _mm512_shrdi_epi64(a,b,1);
 return _mm512_shrdi_epi64(a,b,2);
}
inline V hop(V a,V b){return _mm512_ternarylogic_epi64(a,sr(a,b,1),sr(a,b,2),0x1e);}
inline V spl(U a){return _mm512_set1_epi64(a);}
inline V prep(V a,V b){return _mm512_shldi_epi64(a,b,19);}

inline V ev(V x,int n=13){while(n--)x=hop(x,spl(0));return x;}
inline V add(V x,int q){return _mm512_slli_epi64(x,19)|spl(q);}
inline int inv(int n,U dest,U word){
 U q=word&~U((1<<n)-1);
 for(int j=n-1;j>=0;j--)q^=(evo(q,13)^dest)&(1u<<j);
 return q&524287;
}
mt19937_64 rng;
unsigned char safeQ[1<<19],lossT[64];
vector<int>stock;
int width(U z,int n,int t=13){
 int b[16]={};b[0]=n;
 for(int i=0;i<t;i++){
  int m=b[i];if(m<2)return 0;
  b[i+1]=max(b[i+1],m-2);
  if(m>=6&&i+3<=t)b[i+3]=max(b[i+3],m-int(lossT[(z>>(m-6))&63]));
  z=evo(z,1);
 }
 return b[t];
}

static constexpr int N=14;
struct alignas(64) Board{V x[N];};
template<int C> inline __attribute__((always_inline)) void turn(Board& b,int q){
 V prev=spl(U(q)<<45);
 #pragma GCC unroll 14
 for(int i=0;i<C;i++){V v=b.x[i]; b.x[i]=prep(v,prev);prev=v;}
 for(int k=0;k<13;k++){
  #pragma GCC unroll 13
  for(int i=0;i<C-1;i++)b.x[i]=hop(b.x[i],b.x[i+1]);
  b.x[C-1]=hop(b.x[C-1],spl(0));
 }
}
inline int mask(V v,int j){return _mm512_test_epi64_mask(v,spl(1ull<<j));}
int main(int argc,char**argv){
 FILE*f=fopen("safe19.bin","rb");int v;
 while(fread(&v,4,1,f)){safeQ[v]=1;stock.push_back(v);}fclose(f);
 int nn=atoi(argv[1]),trials=atoi(argv[2]);rng.seed(atoi(argv[3]));
 int want=argc>4?atoi(argv[4]):0xaa;
 int want2=argc>5?atoi(argv[5]):0x3c;
 Board B;fread(&B,1,sizeof(B),stdin);
 int stats[10]={};int goal=975945,mask20=(1<<20)-1;
 for(int t=0;t<trials&&stats[5]<16;t++){
  Board a=B;int route[16];
  for(int k=0;k<nn-1;k++){
   int q=stock[rng()%stock.size()];route[k]=q;
   turn<2>(a,q);
  }
  int q=inv(19,goal,_mm_cvtsi128_si64(_mm512_castsi512_si128(a.x[0]))<<19);
  if(!safeQ[q])continue;stats[0]++;
  turn<2>(a,q);
  if(_mm512_test_epi64_mask(a.x[0]^spl(goal),spl(mask20))!=0)continue;
  route[nn-1]=q;stats[1]++;
  a=B;
  for(int k=0;k<nn;k++)turn<N>(a,route[k]);
  for(int k=0;k<85;k++)turn<N>(a,153202);
  int p=mask(a.x[3],29);
  if(want>=0 && p!=want)continue;
  stats[2]++;
  for(int k=0;k<110;k++)turn<N>(a,153202);
  int m=mask(a.x[8],6);
  if(want2>=0 && m!=want2)continue;
  stats[3]++;
  for(int k=0;k<90;k++)turn<N>(a,153202);
  int p1=mask(a.x[3],29),m1=mask(a.x[8],6);
  if(p1!=p||m1!=(m^255))continue;
  stats[4]++;
  cout<<t<<" "<<p<<" "<<m1;
  for(int i=0;i<nn;i++)cout<<" "<<route[i];
  cout<<endl;stats[5]++;
 }
 for(int i=0;i<7;i++)cerr<<stats[i]<<" ";cerr<<endl;
}

