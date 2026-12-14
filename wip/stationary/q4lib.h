#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using L=uint64_t;
constexpr int W=23,P=4,N=1<<W,H=1<<(W-1),M=N-1;
using V=vector<U>;using A=array<V,4>;
inline U tick(U x,U b){return ((x*2+b)^(x|x>>1))&M;}
inline bool legal(U x,int t){return t==0||((x&1)==(t==3));}
U ground=0b1111101;
A roots;
vector<uint8_t> K[4];int q=8,c=1;
void prepare(){
 if(!roots[0].empty())return;
 FILE *f=fopen("q4sink.txt","r");int r,t,x,d;
 while(fscanf(f,"%d%d%d%d",&r,&t,&x,&d)==4){
  if(t)continue;
  int v=d==5;
  for(U j=0;j<128;j++)roots[v].push_back(x|(j<<16));
  roots[v+2].push_back(ground|(x<<7));
 }
 fclose(f);
 for(auto&R:roots)sort(R.begin(),R.end());
}
int rot(int a){return ((a-1)^1)+1;}
void basin(int cycles=120){
 prepare();
 for(auto&V:K)V.resize(N);
 for(int i=0;i<4;i++)for(U x:roots[i])K[0][x]=1+i;
 for(int j=0;j<cycles;j++){
  int add=0;unsigned changes=0;
  for(int t=3;t>=0;t--){
   auto &r=K[t];auto &s=K[(t+1)&3];
   int lo=t==3?1:0,step=t?2:1;
   for(U x=lo;x<N;x+=step){
    U y=tick(x,t==0);int v=s[y];
    if(!v||(!(x&H)&&s[y^H]!=v))continue;
    if(!t)v=rot(v);
    if(r[x]){if(r[x]!=v)changes++;continue;}
    r[x]=v; if(!t)add++;
   }
  }
  if(changes){fprintf(stderr,"inconsistent %d\n",changes);abort();}
  if(j%8==0)fprintf(stderr,"cycle %d add %d\n",j+1,add);
  if(!add)break;
 }
 for(int t=0;t<4;t++){
  int a[5]={};for(int x:K[t])a[x]++;
  fprintf(stderr,"phase%d %d %d %d %d %d\n",t,a[0],a[1],a[2],a[3],a[4]);
 }
}
void load(){
 prepare();FILE*f=fopen("q4basin.dat","rb");for(auto&A:K){A.resize(N);if(fread(A.data(),1,N,f)!=N)abort();}fclose(f);
}
int used[N];int tag=0;
bool update(V&R,V&Y,U b,int q){
 ++tag;Y.clear();
 for(U x:R){
  if(!b&&((x&1)!=q))return false;
  U y=tick(x,b);
  if(used[y]!=tag){used[y]=tag;Y.push_back(y);}
  if(!(x&H)){y^=H;if(used[y]!=tag){used[y]=tag;Y.push_back(y);}}
 }
 R.swap(Y);return true;
}
bool run(V&R,int n,L c,L q,int limit=200000){
 V r;
 for(int i=0;i<n;i++){
  if(R.size()>limit)return false;
  if(!update(R,r,(c>>i)&1,(q>>i)&1))return false;
 }
 return true;
}
int classify(const V&R,int t){
 int a=0;
 for(U x:R){int y=K[t][x];if(!y)return 0;a|=1<<(y-1);}
 return a;
}
