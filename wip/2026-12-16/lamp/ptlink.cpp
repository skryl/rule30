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


struct Card{int z,w,p;};
struct Node{int j,A,B;int q,r,t;vector<Card>src[2];int out[2][1024];};
vector<Node> nodes[5];
void readFile(string file){
 ifstream f(file);Node n;
 while(f>>n.j>>n.A>>n.B>>n.q>>n.r>>n.t){
  int j=n.j;int mask=(1<<j)-1;
  memset(n.out,0xff,sizeof n.out);
  for(int g=0;g<2;g++){
   int m;f>>m;n.src[g].clear();
   while(m--){
    int z,y;f>>z>>y;
    U w=evo(evo(U(z)<<19|n.q,13)<<19|n.r,13);
    n.src[g].push_back({z,int(w&0x7ffffff),y&mask});
    n.out[g][z&mask]=y&mask;
   }
  }
  nodes[n.A].push_back(n);
 }
}
int main(int argc,char**argv){
 FILE*f=fopen("safe19.bin","rb");int v;
 while(fread(&v,4,1,f)){safeQ[v]=1;stock.push_back(v);}
 fclose(f);
 for(int k=1;k<argc;k++)readFile(argv[k]);
 for(int a=0;a<5;a++){
  auto&ns=nodes[a];auto&ts=nodes[(a+3)%5];
  size_t ways=0,cards=0,reach=0,exits=0;
  int count[5]={};
  for(size_t k=0;k<ns.size();k++){
   auto&n=ns[k];int j=n.j,lo=1<<j,mask=lo-1;
   vector<bool> found(ts.size(),false);
   bool avail=false;
   for(int t=n.t&~mask;t<(n.t&~mask)+lo;t++){
    if(!safeQ[t])continue;
    int y[2][1024];int sz[2]={};bool impossible=false;
    for(int g=0;g<2;g++){
     for(auto&c:n.src[g]){
      int z=evo(U(c.w)<<19|t,13)&mask;int k=0;
      while(k<sz[g]&&y[g][k]!=z)k++;
      if(k==sz[g])y[g][sz[g]++]=z;
     }
     if(sz[g]<2){impossible=true;break;}
    }
    if(impossible)continue;
    ways++;
    for(size_t i=0;i<ts.size();i++){
     auto&m=ts[i];bool ok=true;int score=0;
     for(int g=0;g<2;g++){
      int p=-1;bool good=false;
      for(int h=0;h<sz[g];h++){
       int r=m.out[g][y[g][h]];
       if(r<0)continue;
       if(p==-1){p=r;score++;}
       else if(p!=r){good=true;score++;break;}
      }
      if(!good)ok=false;
     }
     count[score]++;
     if(!ok)continue;
     if(!found[i]){found[i]=true;reach++;}
     avail=true;cards++;
     cout<<a<<" "<<k<<" "<<i<<" "<<n.q<<" "<<n.r<<" "<<t<<" "<<m.q<<" "<<m.r<<" "<<m.t<<endl;
    }
   }
   exits+=avail;
  }
  cerr<<a<<" "<<ns.size()<<" × "<<ts.size()<<" ways="<<ways<<" edges="<<reach<<" exits="<<exits<<" cards="<<cards;
  for(int i=0;i<5;i++)cerr<<" "<<count[i];cerr<<endl;
 }
}

