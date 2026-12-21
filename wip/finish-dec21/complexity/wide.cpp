#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int p,lim; U M,N; long long searched=0,arrivals=0,viable=0,quit=0;
U up(U y,U mask){
  y<<=1;
  y^=y<<1;y^=y<<2;y^=y<<4;y^=y<<8;y^=y<<16;y^=y<<32;
  return y&mask;
}
U canon(U x,U y){
 U z=x<<p|y,m=z;
 for(int i=1;i<p;i++) {
 x=x>>1|(x&1)<<(p-1);y=y>>1|(y&1)<<(p-1);
 m=min(m,x<<p|y);
 }
 return m;
}
vector<U> cand;
unordered_map<U,int> ids;
struct Route{int dest;string tape;};
vector<vector<Route>> edges;
string fmt(U z){string r="";for(int i=0;i<p;i++)r+='0'+((z>>(p+i))&1)+((z>>i)&1);return r;}
int extra=0,hits=0,cyc=0;
void cut(int origin,U x,U y,string &path){
 ++searched;
 if((x>>p)==(x&M)&&(y>>p)==(y&M)){
  arrivals++;
  U g=canon(x&M,y&M);
  if(ids.count(g)){
   U k=up(y,N);
   if(!__builtin_parityll(y)&&(!__builtin_parityll(k|x)||!__builtin_parityll((N^k)|x))){
    ++viable;
    if(viable<=4 && p>7)
     cout<<"joint "<<p<<" "<<fmt(cand[origin])<<" "<<fmt(g)<<" "<<path<<endl;
   }
   edges[origin].push_back({ids.at(g),path});
  }
  return;
 }
 if(__builtin_parityll(y)||path.size()>=(unsigned)lim)return;
 if(++extra>=50000){quit+=extra==50000;return;}
 U k=up(y,N);
 path+='0';cut(origin,k,x|k,path);
 k^=N; path.back()='1';cut(origin,k,x|k,path);
 path.pop_back();
}
void basic(int i){
 U x=cand[i]>>p,y=cand[i]&M;
 string t;
 if(!__builtin_parityll(y)){
  U k=up(y,M);
  for(int b=0;b<2;b++,k^=M){
   auto g=canon(k,x|k);
   if(ids.count(g))edges[i].push_back({ids.at(g),string(1,char('0'+b))});
  }
 }else{
  extra=0;
  x|=x<<p;y|=y<<p;U k=up(y,N);
  for(int b=0;b<2;b++,k^=N){
    t=string(1,char('0'+b));cut(i,k,x|k,t);
  }
 }
}
void detect(){
 int n=cand.size();
 vector<int> mark(n,-1),low(n),stack,cc(n,-1);
 int next=0;
 function<void(int)> visit=[&](int i){
  mark[i]=low[i]=next++;stack.push_back(i);
  for(auto &r:edges[i]){
   int j=r.dest;
   if(mark[j]==-1){visit(j);low[i]=min(low[i],low[j]);}
   else if(cc[j]<0)low[i]=min(low[i],mark[j]);
  }
  if(mark[i]==low[i]){
   int a=stack.size();int v;
   do{v=stack.back();stack.pop_back();cc[v]=i;}while(v!=i);
   if(a-int(stack.size())>1)cyc++;
  }
 };
 for(int i=0;i<n;i++)if(mark[i]<0)visit(i);
 for(int i=0;i<n;i++)for(auto&r:edges[i])if(cc[i]==cc[r.dest]&&r.tape.size()>1){
  hits++;
  if(hits<=4)cout<<"RETURN "<<p<<" "<<fmt(cand[i])<<" "<<fmt(cand[r.dest])<<" "<<r.tape<<endl;
 }
}
void scan(int orig){int k=min(18,orig);
 p=k;M=(1ull<<p)-1;N=~0ull>>(64-2*p);
 vector<U> a{0};unordered_set<U> seen{0};
 for(int i=0;i<(int)a.size();i++){
  U x=a[i]>>p,y=a[i]&M,h=up(y,M);
  for(int b=0;b<2;b++,h^=M){
    U z=h<<p | (x|h);
    if(seen.insert(z).second)a.push_back(z);
  }
 }
 ids.clear();cand.clear();edges.clear();

 int w=p;
 U wm=M;
 p=orig;M=(1ull<<p)-1;N=~0ull>>(64-2*p);
 unordered_map<U,vector<int>> idx; int nf=0;
 for(U z:a){
    U x=z>>w,y=z&wm;
    for(int j=0;j<3;j++){
      U xx=((x<<1)|(j==2))&wm,yy=((y<<1)|(j>0))&wm;
      U v=xx<<w|yy;
      if(seen.count(v))idx[z].push_back(j);
    }
 }
 auto add=[&](U x,U y,U base){
    U u=canon(x,y);if(ids.count(u))return;
    for(int i=0;i<w;i++){
       auto j=(y&wm)|((x&wm)<<w);
       if(j<base || !seen.count(j))return;
       x=((x<<1)|(x>>(p-1)))&M;y=((y<<1)|(y>>(p-1)))&M;
    }
    ids[u]=cand.size();cand.push_back(u);
 };
 for(U z:a){
  U x=z>>w,y=z&wm;
  function<void(U,U,int)> next=[&](U x,U y,int l){
    U key=(x&wm)<<w|(y&wm);if(key<z)return;
    if(l==p){add(x,y,z);return;}
    for(int i:idx[key])next((x<<1)|(i==2),(y<<1)|(i>0),l+1);
  };
  next(x,y,w);
 }
 edges.resize(cand.size());searched=arrivals=viable=quit=hits=cyc=0;
 for(int i=0;i<(int)cand.size();i++)basic(i);
 detect();
 cout<<p<<" raw "<<a.size()<<" legal "<<cand.size()<<" attempts "<<searched<<" arrival "<<arrivals<<" joins "<<viable<<" hit "<<hits<<" scc "<<cyc<<" cut "<<quit<<" elapsed "<<1.*clock()/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
 if(argc!=4 || atoi(argv[1])<1 || atoi(argv[1])>atoi(argv[2]) || atoi(argv[2])>32 || atoi(argv[3])<1 || atoi(argv[3])>4096)return 2;

 lim=atoi(argv[3]);
 for(int k=atoi(argv[1]);k<=atoi(argv[2]);k++)scan(k);
}
