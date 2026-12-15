#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <map>
#include <string>
#include <unordered_map>
using C=uint32_t;
using V=std::pair<C,C>;
struct H{size_t operator()(V z)const{return z.first*6364136223846793005ULL^z.second;}};
std::vector<V> cand;
std::unordered_map<V,int,H> seen;
int L;C mask;std::vector<std::vector<int>> E;
void insert(C x,C y){
 if(__builtin_parity(y))return;
 auto it=seen.emplace(V{x,y},cand.size());
 if(it.second)cand.push_back({x,y});
}
std::string word(V z){
 std::string s;
 for(int i=0;i<L;i++)s+=char('0'+(z.first>>i&1)+(z.second>>i&1));
 return s;
}
std::vector<int> id,low,stack;std::vector<bool> ins;
int i=1;
bool primitive(V v){
 auto [a,y]=v;
 for(int p=1;p<L;p++)if(L%p==0 && (((a<<p)|(a>>(L-p)))&mask)==a && (((y<<p)|(y>>(L-p)))&mask)==y)return false;
 return true;
}
void dfs(int v){
 low[v]=id[v]=++i;
 stack.push_back(v);ins[v]=true;
 for(int w:E[v]){
  if(!id[w]){dfs(w);low[v]=std::min(low[v],low[w]);}
  else if(ins[w])low[v]=std::min(low[v],id[w]);
 }
 if(low[v]==id[v]){
  int k=0,m=0;std::string a="z",b="z";int x;
  do{x=stack.back();stack.pop_back();ins[x]=false;k++;
     if(primitive(cand[x])){m++;a=std::min(a,word(cand[x]));}else b=std::min(b,word(cand[x]));
  }while(x!=v);
  if(k>=2&&m)printf("%d %d %d %s %s\n",L,k,m,a.c_str(),b.c_str());
 }
}
void enumerate(int l,C a,C y,bool prev){
 if(l==L){
  if(!prev||(a&1))insert(a,y);
  return;
 }
 if(!prev){
  enumerate(l+1,a,y,false);
  enumerate(l+1,a,y|(1u<<l),true);
 }
 enumerate(l+1,a|(1u<<l),y|(1u<<l),false);
}
int main(int argc,char **argv){
 for(L=2;L<=atoi(argv[1]);L++){
  mask=(1u<<L)-1;cand.clear();seen.clear();E.clear();i=1;
  enumerate(0,0,0,false);
  int n=cand.size();
  E.resize(n);id.assign(n,0);low.assign(n,0);ins.assign(n,false);
  for(int j=0;j<n;j++){
   auto [a,y]=cand[j];
   C z=y;
   for(int p=1;p<L;p*=2)z^=z<<p;
   z=(z<<1)&mask;
   for(C x:{z,z^mask}){
    auto it=seen.find({x,x|a});
    if(it!=seen.end())E[j].push_back(it->second);
   }
  }
  for(int j=0;j<n;j++)if(!id[j])dfs(j);
  fprintf(stderr,"L=%d n=%d\n",L,n);fflush(stdout);
 }
}
