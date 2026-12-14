#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
struct Sink {
 int size,cycles;
 vector<U> A,B;
 uint64_t req,care;
 bool operator<(const Sink&v)const{return size<v.size;}
};
struct Clock {
 int W,P,M,H,N;
 uint64_t b;
 vector<U> idx,L,S,comp,depth;
 int start=0;
 vector<Sink> sinks;
 Clock(int w,int p,uint64_t code):W(w),P(p),M((1<<w)-1),H(1<<(w-1)),N(p<<w),b(code),
 idx(N),L(N),comp(N),depth(N){ }
 inline U image(U v){
   U t=v>>W,x=v&M;
   return ((((x<<1)|((b>>t)&1)) ^ (x | (x>>1))) & M) | (((t+1<P)?t+1:0)<<W);
 }
 void run(bool verbose=false){
   U step=1,cc=1; vector<pair<U,int>> stack;
   for(U root=0;root<N;root++){
    if(idx[root])continue;
    stack={{root,0}};
    while(!stack.empty()){
     U u=stack.back().first;int i=stack.back().second++;
     if(i==0){idx[u]=L[u]=step++;depth[u]=stack.size();S.push_back(u);}
     if(i==0||i==1&&!(u&H)){
      U v=image(u)^(i?H:0);
      if(!idx[v])stack.emplace_back(v,0);
      else if(!comp[v])L[u]=min(L[u],idx[v]);
      continue;
     }
     if(idx[u]==L[u]){
      int top=S.size();
      do {comp[S[--top]]=cc;}while(S[top]!=u);
      if(S.size()-top>=P){
       bool ok=true;int cycle=0;
       for(int j=top;j<(int)S.size();j++){
        U a=S[j],v=image(a);
        if(comp[v]!=cc){ok=false;break;}
        cycle=std::gcd(cycle,abs(int(depth[a])+1-int(depth[v])));
        if(!(a&H)){
          v^=H;
          if(comp[v]!=cc){ok=false;break;}
          cycle=std::gcd(cycle,abs(int(depth[a])+1-int(depth[v])));
        }
       }
       if(ok){
        vector<U>A(P,M),B(P,0);
        for(int j=top;j<(int)S.size();j++){
         U a=S[j],t=a>>W;
         A[t]&=(a&M);B[t]|=(a&M);
        }
        uint64_t r=0,m=0;
        for(int j=0;j<P;j++){r|=uint64_t(A[j]&1)<<j;m|=uint64_t((A[j]^B[j])&1)<<j;}
        if(!(m&~b)){for(int j=top;j<(int)S.size();j++){U a=S[j]; printf("%u %d %d %d\n",r,a>>W,a&M,depth[a]%cycle);}}
        if(!(m&~b))sinks.push_back({int(S.size()-top),cycle,A,B,r&~b,m});
        else if(verbose)cerr<<"u "<<(S.size()-top)<<" cyc "<<cycle<<" "<<m<<endl;
       }
      }
      cc++;S.resize(top);
     }
     stack.pop_back();
     if(!stack.empty()){U p=stack.back().first;L[p]=min(L[p],L[u]);}
    }
   }
 }
 int shared(){
   int c=0;
   for(int i=0;i<sinks.size();i++)for(int j=0;j<i;j++)if(sinks[i].req==sinks[j].req)c++;
   return c;
 }
 void log(int m=0){
  if(sinks.size()<=m)return;
  cout<<W<<" p"<<P<<" c"<<b<<" n"<<sinks.size()<<" pairs"<<shared();
  for(auto& z:sinks){
   U a=z.A[0],b=z.B[0];
   cout<<" |"<<z.size<<" q"<<z.req<<" cyc"<<z.cycles<<" ";
   for(int i=0;i<W;i++){if((a^b)>>i&1)cout<<".";else cout<<(a>>i&1);}
  }
  cout<<endl;
 }
};
int main(int argc,char**argv){Clock c(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));c.run();}
