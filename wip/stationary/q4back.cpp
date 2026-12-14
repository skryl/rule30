#include "q4lib.h"
struct Word{L c,q;int len;V x;};
uint64_t hashV(const V&v){L a=0x123e456789abcdefULL;for(U x:v)a=(a^x)*0x100000001b3ULL;return a;}
U previous(U y,int a){
 U x=a<<22;
 for(int i=21;i>=0;i--)x|=(((y>>(i+1))^((x>>(i+1))|(x>>(i+2))))&1)<<i;
 return x;
}
void extend(const Word&r,vector<Word>&A,int minSize,unordered_set<L>&seen){
 int mark=++tag;for(U x:r.x)used[x]=mark;
 V w[3];
 for(U y:r.x){
  for(int a=1;a>=0;a--){
   if(!a&&used[y^H]!=mark)continue;
   U x=previous(y,a);int c=(y^(x|x>>1))&1;
   if(tick(x,c)!=y)abort();
   int i=c?2:x&1;w[i].push_back(x);
  }
 }
 for(int i=0;i<3;i++)if(w[i].size()>=minSize){
  sort(w[i].begin(),w[i].end());L h=hashV(w[i]);if(!seen.insert(h).second)continue;
  A.push_back({(r.c<<1)+(i==2),(r.q<<1)+(i==1),r.len+1,move(w[i])});
 }
}
int main(int argc,char**argv){
 load();int phase=atoi(argv[1]),D=atoi(argv[2]),mask=atoi(argv[3]),minSize=atoi(argv[4]);
 vector<Word>A={{0,0,0,{}}},B;unordered_set<L>seen;
 for(U x=0;x<N;x++)if((1<<K[phase][x])&mask)A[0].x.push_back(x);
 for(int d=1;d<=D;d++){
  seen.clear();B.clear();for(auto&r:A)extend(r,B,minSize,seen);
  L total=0,mx=0;
  for(auto&r:B){
   total+=r.x.size();mx=max<L>(mx,r.x.size());int yes=0;
   for(int v=0;v<4;v++)if(r.x.size()>=roots[v].size()&&all_of(roots[v].begin(),roots[v].end(),[&](U x){return binary_search(r.x.begin(),r.x.end(),x);} ))yes|=1<<v;
   if(yes)printf("match %d c%llu q%llu %d %lu\n",d,(unsigned long long)r.c,(unsigned long long)r.q,yes,r.x.size());
  }
  fprintf(stderr,"depth %d n=%lu sum=%lu max=%lu\n",d,B.size(),total,mx);fflush(stdout);
  if(total>10000000||B.empty())break;A.swap(B);
 }
}
