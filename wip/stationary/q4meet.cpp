#define main hidden_back
#include "q4back.cpp"
#undef main
vector<Word> paths;
int idx[N];V chain,which;
constexpr int D=4;
using R=array<U,D*4>;
long long nodes=0,parts=0,matchCount=0,ver=0,valid=0;int counts[65536];
int T,phase,limit;
bool stepAll(U b,int k,const R&r,R&v,int n){
 for(int i=0;i<4*D;i++){
  if(!b&&((r[i]&1)!=k))return false;
  v[i]=tick(r[i],b);
  if(!(r[i]&H)&&((unsigned(n*325187u+i*11u+r[i])*237978493u)>>31))v[i]^=H;
 }
 return true;
}
void full(int n,L c,L q, const R&u,const Word&w){
 ++parts;R X=u,V;
 for(int t=0;t<T;t++){
  if(!stepAll((w.c>>t)&1,(w.q>>t)&1,X,V,t+n))return;
  X=V;
 }
 ++matchCount;
 int z=0;
 for(int i=0;i<4*D;i++){
  int a=K[phase][X[i]];if(!a)return;
  z|=1<<(4*(i/D)+a-1);
 }
 if(counts[z]>12)return;
 ++ver;c|=w.c<<n;q|=w.q<<n;n+=T;A S=roots;z=0;
 for(int d=0;d<4;d++){
  int v=d^2;
  if(!run(S[v],n,c,q))return;
  int a=classify(S[v],phase);if(!a)return;
  z|=a<<(4*v);
 }
 ++valid;if(++counts[z]>12)return;
 printf("%04x n%d c%llu q%llu t%d\n",z,n,(unsigned long long)c,(unsigned long long)q,phase);fflush(stdout);
}
void seek(int n,L c,L q,const R&u){
 ++nodes;
 for(int v=0;v<4;v++){
   int i=idx[u[D*v]];
   while(i){
    Word&w=paths[which[i]];bool ok=true;
    for(int j=1;j<D;j++)if(!binary_search(w.x.begin(),w.x.end(),u[D*v+j])){ok=false;break;}
    if(ok)full(n,c,q,u,w);
    i=chain[i];
   }
 }
 if(n==limit)return;
 R V;
 for(U b=1;;b--){
   int k=b?0:u[0]&1;
   if(stepAll(b,k,u,V,n))seek(n+1,c|(L(b)<<n),q|(L(k)<<n),V);
   if(!b)break;
 }
}
int main(int argc,char**argv){
 load();phase=atoi(argv[1]);T=atoi(argv[2]);limit=atoi(argv[3]);int minSize=atoi(argv[4]);
 paths={{0,0,0,{}}};vector<Word>B;unordered_set<L>seen;
 for(U x=0;x<N;x++)if(K[phase][x]>2)paths[0].x.push_back(x);
 for(int d=1;d<=T;d++){seen.clear();B.clear();for(auto&r:paths)extend(r,B,minSize,seen);paths.swap(B);}
 chain.push_back(0);which.push_back(0);
 for(int i=0;i<paths.size();i++)for(U x:paths[i].x){
   int j=chain.size();chain.push_back(idx[x]);which.push_back(i);idx[x]=j;
 }
 fprintf(stderr,"Paths %lu edges %lu\n",paths.size(),chain.size());
 R a;for(int i=0;i<D*4;i++)a[i]=roots[i/D][(i%D)*roots[i/D].size()/D];
 seek(0,0,0,a);
 fprintf(stderr,"n%lld p%lld m%lld v%lld safe%lld\n",nodes,parts,matchCount,ver,valid);
}
