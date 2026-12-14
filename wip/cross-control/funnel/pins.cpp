#include <algorithm>
#include <array>
#include <bit>
#include <vector>
#include <string>
#include <unordered_set>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using W=uint32_t; using U=uint64_t;
using V=vector<W>;
struct S {
 int n;
 V x,y;
 bool valid() const{
   int i=0,j=0;
   while(i<x.size()&&j<y.size()){
     if(x[i]==y[j])return false;
     if(x[i]<y[j])++i;else ++j;
   }
   return true;
 }
 static bool both(const V&v,int n){
   if(v.size()&1)return false;
   int h=v.size()/2;
   for(int i=0;i<h;i++)if((v[i]|(1u<<(n-1)))!=v[h+i] || v[i]>=v[h])return false;
   return true;
 }
 void compress(){
   while(n>1&&both(x,n)&&both(y,n)){
     x.resize(x.size()/2);y.resize(y.size()/2);--n;
   }
 }
 static int head(const V&v){
   int r=0;for(auto z:v){r|=1<<(z&1);if(r==3)break;}return r;
 }
 static V move(const V&v,int n,int c){
   V r;r.reserve(2*v.size());
   if(c<2){
     for(W z:v){
      W a=((z<<1)^c^(z|z>>1))&((1u<<n)-1);
      r.push_back(a);
      if(z<(1u<<(n-1)))r.push_back(a^(1u<<(n-1)));
     }
     sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());
   }else for(W z:v)r.push_back((z<<1)+(c-2));
   return r;
 }
 S next(int c)const{
    S t{n+(c>=2),move(x,n,c),move(y,n,c)};
    if(c<2)t.compress();
    return t;
 }
 U hash() const {
   U z=n;
   for(W w:x)z=(z^(w+11))*0x4d595df4d0f33173ULL;
   z=(z^0xffa089abadbeef78ULL)*0x4d595df4d0f33173ULL;
   for(W w:y)z=(z^(w+11))*0x4d595df4d0f33173ULL;
   return z;
 }
};
struct Node{S s;string path;};
int main(int argc,char**argv){
 int a=argc<=1?0:atoi(argv[1]),maxn=argc<=2?9:atoi(argv[2]),maxd=argc<=3?24:atoi(argv[3]);
 S start{3,{0,4,1},{2,6,5}};
 if(a==1)start={3,{0,4,5},{2,6,1}};
 if(a>=2){
  const int mask=atoi(argv[4]);
  start={3,{},{}};
  for(int i=0;i<8;++i){
   if((i&3)==3||(!(i&1)&&!(mask&(1<<i))))continue;
   bool b=(i&1)?((a&1)^(i>>2)):(i>>1&1);
   (b?start.y:start.x).push_back(i);
  }
 }
 sort(start.x.begin(),start.x.end());sort(start.y.begin(),start.y.end());start.compress();
 vector<Node> work{{start,""}};unordered_set<U> visited;
 for(int d=0;d<=maxd;++d){
   vector<Node> more;
   for(auto&node:work){
     auto&s=node.s;
     auto x=S::head(s.x),y=S::head(s.y);
     if(x!=y&&x!=3&&y!=3){
       printf("found %d neg=%d n=%d %s\n",d,x==2,s.n,node.path.c_str());
       return 0;
     }
     for(int c=(x|y)==3;c<(s.n>=maxn?2:4);++c){
       auto t=s.next(c); if(!t.valid()||!visited.emplace(t.hash()).second)continue;
       more.push_back({std::move(t),node.path+char('0'+c)});
     }
   }
   fprintf(stderr,"depth %d seen %zu queued %zu\n",d,visited.size(),more.size());
   work.swap(more);if(work.empty()||work.size()>2000000)break;
 }
}
