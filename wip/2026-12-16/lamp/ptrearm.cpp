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

int main(int argc,char**argv){
 FILE*f=fopen("safe19.bin","rb");int v;
 while(fread(&v,4,1,f)){safeQ[v]=1;stock.push_back(v);}
 fclose(f);
 int n=atoi(argv[1]),trials=atoi(argv[2]);rng.seed(atoi(argv[3]));
 U A=argc>4?strtoull(argv[4],nullptr,10):39715441821324072ull;
 U B=argc>5?strtoull(argv[5],nullptr,10):37708443895249704ull;
 int W=argc>6?atoi(argv[6]):12;
 int P[]={78,238,26,50,178};
 int tar[2],mask=(1<<(W+8))-1;
 int found[4]={},stats[8]={};
 for(int i=0;i<=1;i++)tar[i]=(P[i]<<W)+(140453>>(19-W));
 for(int t=0;t<trials;t++){
  U a=A,b=B;
  int route[32]={};
  for(int j=0;j<n-1;j++){
   int q=stock[rng()%stock.size()];route[j]=q;
   a=evo(a<<19|q,13);b=evo(b<<19|q,13);
  }
  if(((a^b)&((1<<(W+7))-1))==0)continue;
  stats[0]++;
  for(int v=0;v<4;v++){
   if(found[v]>=4)continue;
   int Aout=tar[v&1]|(v>>1)<<(W-1),Bout=Aout^(1<<(W-1));
   int q=inv(min(19,W+8),Aout,(a<<19)|(rng()&524287));
   if(!safeQ[q])continue;stats[1]++;
   if((evo(a<<19|q,13)&mask)!=Aout)continue;stats[2]++;
   U y=evo(b<<19|q,13);
   if(((y^Aout)>>(W-1)&1)==0)continue;stats[3]++;
   if((y&mask)!=Bout)continue;stats[4]++;
   route[n-1]=q;
   cout<<v<<" "<<W<<" "<<n;
   for(int i=0;i<n;i++)cout<<" "<<route[i];
   cout<<endl;found[v]++;
  }
  if(found[0]&&found[1])break;
 }
 for(int i=0;i<5;i++)cerr<<stats[i]<<" ";cerr<<endl;
}

