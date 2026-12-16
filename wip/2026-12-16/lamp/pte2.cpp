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
 int t=atoi(argv[1]),runs=atoi(argv[2]);rng.seed(atoi(argv[3]));
 int z=atoi(argv[5]);int n=z+9;
 int A=argc>=5?atoi(argv[4]):210,B=0;
 int hits[2]={},cnt[10]={},dif[1024]={};
 for(int it=0;it<runs;it++){
  U a=rng()&((1ull<<(n+7))-1),b=rng()&((1ull<<(n+7))-1);int wa=n+7,wb=n+7;
  int path[128];
  for(int m=0;m<t-1;m++){
   int q=stock[rng()%stock.size()];
   U x=U(q)|(a<<19),y=U(q)|(b<<19);
   wa=min(38,width(x,wa+19));wb=min(38,width(y,wb+19));
   a=evo(x,13);b=evo(y,13);path[m]=q;
   if(min(wa,wb)<8||((a^b)&0x3ffff)==0)break;
  }
  if(min(wa,wb)<8||((a^b)&0x3ffff)==0)continue;
  cnt[0]++;
  for(int j=0;j<4;j++){
   int v=(A<<(z+1))+(rng()&((2<<z)-1)),u=v^(1<<z);
   int q=inv(n,v,(a<<19)|(rng()&524287));
   if(!safeQ[q])continue;cnt[1]++;
   U x=q|(a<<19),y=q|(b<<19);
   if(((evo(y,13)^u)&(511<<z))!=0) continue; cnt[2]++; u=evo(y,13)&((1<<n)-1);
   if(min(width(x,wa+19),width(y,wb+19))<n)continue;cnt[3]++;
   if(hits[(v>>z)&1]++<10){
    cout<<z<<" "<<a<<" "<<b<<" "<<v<<" "<<u;
    for(int m=0;m<t-1;m++)cout<<" "<<path[m];
    cout<<" "<<q<<endl;
   }
  }
  if(min(hits[0],hits[1])>=4)break;
 }
 for(int i=0;i<10;i++)cerr<<i<<'='<<dif[i]<<' ';cerr<<endl;cerr<<t<<" "<<cnt[0]<<" "<<cnt[1]<<" "<<cnt[2]<<" "<<cnt[3]<<" "<<hits[0]<<" "<<hits[1]<<endl;
}
