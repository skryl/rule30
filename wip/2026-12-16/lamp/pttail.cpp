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

const int W=153202;
U adv(U z,int&h){
 U y=(z<<19)|W;
 h=min(44,width(y,h+19));
 return evo(y,13)&((1ull<<h)-1);
}
int main(int argc,char**argv){
 FILE*f=fopen("loss.bin","rb");if(fread(lossT,1,64,f)!=64)return 1;fclose(f);
 int low=atoi(argv[1]),high=atoi(argv[2]),phase=atoi(argv[3]);int P[]={78,238,26,50,178};
 U z=1097+(P[phase]<<12);int h=20;
 for(int j=0;j<25;j++)z=adv(z,h);
 cout<<"base "<<phase<<" "<<z<<" "<<h<<endl;
 for(int k=low;k<=high;k++){
  int n=1<<k;
  vector<int>ptr(n,-1),seen(n,-1);
  int cover=0,qualified=0,cycles=0,live=0,mixed=0;
  for(int v=0;v<n;v++){
   U x=z|(U(v)<<h);int w=h+k;
   for(int j=0;j<5;j++)x=adv(x,w);
   if(w<h+k)continue;
   if((x&((1<<h)-1))!=z)abort();
   ptr[v]=(x>>h)&(n-1);cover++;
  }
  for(int v=0;v<n;v++){
   int i=v;while(i>=0&&seen[i]==-1){seen[i]=v;i=ptr[i];}
   if(i<0||seen[i]!=v)continue;
   cycles++;int j=i,rank=0;
   do{
    live++;rank++;j=ptr[j];
   }while(j!=i);
   if(cycles<6)cout<<" ("<<i<<","<<rank<<")";
  }
  cout<<" k="<<k<<" cover="<<cover<<" cycles="<<cycles<<" active="<<live<<endl;
 }
}

