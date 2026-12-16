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

inline U turn(U z,int q){
 __uint128_t y=((__uint128_t)z<<19)|q;
 for(int i=0;i<13;i++)y^=(y>>1)|(y>>2);
 return y;
}
int main(int argc,char**argv){
 FILE*f=fopen("safe19.bin","rb");int v;
 while(fread(&v,4,1,f)){safeQ[v]=1;stock.push_back(v);}
 fclose(f);
 int n=atoi(argv[1]),trials=atoi(argv[2]);rng.seed(atoi(argv[3]));
 U Y[4];for(int i=0;i<4;i++)Y[i]=strtoull(argv[4+i],nullptr,10);
 int stats[7]={},mask=(1<<20)-1,tar=975945;
 for(int t=0;t<trials;t++){
  U z[4];memcpy(z,Y,32);
  int route[16];
  for(int j=0;j<n-1;j++){
   int q=stock[rng()%stock.size()];route[j]=q;
   for(int i=0;i<4;i++)z[i]=turn(z[i],q);
  }
  int q=inv(19,tar,z[0]<<19);
  if(!safeQ[q])continue;
  stats[0]++;
  bool ok=true;
  for(int i=0;i<4;i++){
   z[i]=turn(z[i],q);
   if((z[i]&mask)!=tar){ok=false;break;}
   stats[i+1]++;
  }
  if(!ok)continue;
  route[n-1]=q;
  int minb=64,maxb=0;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++){
   U x=z[i]^z[j];int d=x?__builtin_ctzll(x):64;
   minb=min(d,minb);maxb=max(d,maxb);
  }
  cout<<minb<<" "<<maxb;
  for(int i=0;i<n;i++)cout<<" "<<route[i];
  cout<<'\n';
  if(stats[4]>=12000)break;
 }
 for(int i=0;i<5;i++)cerr<<stats[i]<<" ";cerr<<endl;
}

