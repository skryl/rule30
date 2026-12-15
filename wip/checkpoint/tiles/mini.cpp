#define main dummyMain
#include "pass.cpp"
#undef main
bool low(V a){
  C p=(1ull<<(L/2))-1;
  return (a.first&p)==a.first>>(L/2)&&(a.second&p)==a.second>>(L/2);
}
struct Edge {int to;bool bit;};
struct Loss {int start,end;bool bit;};
std::vector<std::vector<Edge>> E;
std::vector<Loss> losses;
std::vector<int> Q,parent,when;
int tag=0;
std::string path(int a,int b){
 Q.clear();Q.push_back(a);++tag;when[a]=tag;
 for(int j=0;j<Q.size();j++){
  int k=Q[j];
  if(k==b){
    std::string s;
    while(k!=a){
     s+=char('0'+(cand[k].first&1));k=parent[k];
    }
    return s;
  }
  for(auto [z,c]:E[k])if(when[z]!=tag){
   when[z]=tag;parent[z]=k;Q.push_back(z);
  }
 }
 return "!";
}
int main(int argc,char**argv){
 N=atoi(argv[1]);L=atoi(argv[2]);M=(1u<<N)-1;ext(strtoul(argv[3],nullptr,0));
 E.resize(cand.size());parent.resize(cand.size());when.resize(cand.size());
 for(int i=0;i<cand.size();i++){
  auto [a,y]=cand[i];
  if(__builtin_parityll(y))continue;
  C z=y;
  for(int b=1;b<L;b*=2)z^=z<<b;
  z=(z<<1)&mask;
  for(C x:{z,z^mask}){
   C v=x|a;
   int k=seen.at({x,v});
   E[i].push_back({k,bool(x&1)});
   if(!low(cand[i])&&low(cand[k]))losses.push_back({i,k,bool(x&1)});
  }
 }
 for(auto [s,t,v]:losses){
  auto p=path(t,s);
  if(p!="!")p=char('0'+v)+p;
  printf("%d %d %s %s %s\n",(int)p.size(),(int)init(s).size(),word(cand[s]).c_str(),word(cand[t]).c_str(),p.c_str());
 }
}
