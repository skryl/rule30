#include <bits/stdc++.h>
using namespace std;
constexpr int S=625;
constexpr int G=0*125+4*25+2*5+3;
constexpr int I=4*125+2*25+0*5+1;
struct Edge{int a,b,m,p,v;int map[S];};
vector<Edge> e;
int mask0[S],good[S];
int step[S];
void setup(){
 for(int i=0;i<S;i++){
   mask0[i]=(1<<(i/125))|(1<<(i/25%5))|(1<<(i/5%5))|(1<<(i%5));
   good[i]=!(mask0[i]&2);
 }
 ifstream f("pitchlogic.table");
 Edge g;
 int t[5];
 while(f>>g.a>>g.b){
   for(auto&c:t)f>>c;
   f>>g.p>>g.v>>g.m;
   for(int i=0;i<5;i++)if(t[i]==5)g.p&=~(1<<i);
   for(int i=0;i<S;i++)g.map[i]=125*t[i/125]+25*t[i/25%5]+5*t[i/5%5]+t[i%5];
   e.push_back(g);
 }
}
using T=vector<pair<int,int>>;
int run(int start, int n, const T& more){
 vector<Edge*> data;
 vector<int> masks;
 int front[2][S];int cnt=1;front[0][0]=start;int stamp[S]={};
 for(int i=0;i<int(e.size());i++)if(e[i].m){
  data.push_back(&e[i]);masks.push_back(e[i].m&e[i].p);
 }
 for(auto [idx,mask]:more){data.push_back(&e[idx]);masks.push_back(mask&e[idx].p);}
 for(int d=0;d<n;d++){
   int next=0;
   int *u=front[d&1],*v=front[(d+1)&1];
   for(int j=0;j<int(data.size());j++){
      int m=(masks[j]&((d%5==2||d%5==4)?data[j]->v:31))^31;
      for(int k=0;k<cnt;k++)if(!(mask0[u[k]]&m)){
       int y=data[j]->map[u[k]];
       if(stamp[y]<=d){stamp[y]=d+1;v[next++]=y;}
      }
   }
   cnt=next;
 }
 int hits=0;
 for(int i=0;i<cnt;i++)hits+=good[front[n&1][i]];
 return hits;
}
int main(){
 setup();
 vector<int> old,nw;
 for(int i=0;i<int(e.size());i++){
  Edge &g=e[i];
  if(g.m){if(g.p&~g.m)old.push_back(i);}
  else nw.push_back(i);
 }
 for(int d:{5,10}){
  int best=0;
  for(int z=0;z<(1<<int(old.size()));z++){
    vector<int> key;
    for(int k=0;k<old.size();k++)if((z>>k)&1){key.push_back(old[k]);e[old[k]].m|=e[old[k]].p;}
    int a=run(I,d,{}),b=run(G,d,{});
    int score=(a+b)*100-int(key.size());
    if(score>best){best=score;cout<<"score "<<d<<" "<<a<<" "<<b<<" add:";for(int k:key) cout<<" "<<e[k].a<<"/"<<e[k].b; cout<<endl;}
    if(d==5&&a>=245&&b>=215){
     for(int j:nw){
       int x=run(I,d,{{j,31}}),y=run(G,d,{{j,31}});
       int v=(x+y)*100-int(key.size())-5;
       if(v>best){best=v; cout<<"score "<<d<<" "<<x<<" "<<y<<" add:";for(int k:key)cout<<" "<<e[k].a<<"/"<<e[k].b;cout<<" + "<<e[j].a<<"/"<<e[j].b<<endl;}
     }
    }
    for(int k:key)e[k].m&=~(e[k].p&0);
    e.clear();setup();
  }
 }
}

