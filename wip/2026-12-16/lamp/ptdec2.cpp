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
 f=fopen("loss.bin","rb");if(fread(lossT,1,64,f)!=64)return 1;fclose(f);
 int j=atoi(argv[1]),turns=atoi(argv[2]);int runs=atoi(argv[3]);rng.seed(atoi(argv[4]));
 int lo=1<<j,n=9+j,p=(140453>>(18-j))&(lo-1),wmask=(1<<(n+7))-1;
 int code=atoi(argv[5]);
 int P[]={78,238,26,50,178};
 vector<int>targets,good;
 for(int i=0;i<4;i++)if(code>>i&1)targets.push_back(P[i%2]<<(j+1)|(i>>1)<<j|p);
 ifstream g("ptread"+to_string(j)+".log");int x,y;
 while(g>>x>>y)if((y&code)==code)good.push_back(x);
 cerr<<"j="<<j<<" p="<<p<<" q="<<good.size()<<" "<<targets[0]<<" "<<targets[1]<<" "<<targets[2]<<endl;
 if(good.empty())return 0;
 struct Data{U b[3];};
 vector<Data>hits(wmask+1);
 int found=0;
 for(int group=0;group<good.size();group+=64){
  memset(hits.data(),0,hits.size()*sizeof(Data));
  for(int m=group;m<min(group+64,int(good.size()));m++){
   U bit=1ull<<(m-group);
   V q=spl(good[m]);int counts[3]={};
   for(int r=0;r<=wmask;r+=8){
    V b=spl(r)+_mm512_setr_epi64(0,1,2,3,4,5,6,7);
    V out=ev(_mm512_slli_epi64(b,19)|q)&spl((1<<n)-1);
    for(int i=0;i<3;i++){
     int z=_mm512_cmpeq_epi64_mask(out,spl(targets[i]));
     counts[i]+=__builtin_popcount(z);
     while(z){hits[r+__builtin_ctz(z)].b[i]|=bit;z&=z-1;}
    }
   }
   if(m<3)cerr<<good[m]<<" "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]<<endl;
  }

  int ct=0,pairs[3]={};int can[3]={};
  cerr<<"table ready"<<endl;
  for(int it=0;it<runs;it++){
   int q=stock[rng()%stock.size()];
   U b[3]={};
   for(int k=0;k<turns;k+=8){
    V x=_mm512_setr_epi64(rng(),rng(),rng(),rng(),rng(),rng(),rng(),rng());
    V out=ev(add(x,q))&spl(wmask);
    alignas(64) U y[8];_mm512_store_si512(y,out);
    for(int i=0;i<8;i++)for(int d=0;d<3;d++)b[d]|=hits[y[i]].b[d];
   }
   for(int d=0;d<3;d++){
    if(b[d])can[d]++;
    if(b[d]&b[(d+1)%3])pairs[d]++;
   }
   U a=b[0]&b[1]&b[2];if(!a)continue;
   ct++;
   while(a){
    int k=group+__builtin_ctzll(a);a&=a-1;cout<<q<<" "<<good[k]<<endl;
   }
  }
  cerr<<"can "<<can[0]<<" "<<can[1]<<" "<<can[2]<<" pairs "<<pairs[0]<<" "<<pairs[1]<<" "<<pairs[2]<<" ct="<<ct<<endl;
 }
}

