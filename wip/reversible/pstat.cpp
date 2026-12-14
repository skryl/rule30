#include<bits/stdc++.h>
using namespace std;
using U=__uint128_t; using V=uint64_t;
int P;U M;
struct State{
 U A,B;
 int p;
 int lev;
 U primitive(U v)const{v<<=1;v^=v<<1;v^=v<<2;v^=v<<4;v^=v<<8;v^=v<<16;v^=v<<32;v^=v<<64;return v;}
 template<class F>void children(F f)const{
  bool tap=__builtin_parityll(B)^__builtin_parityll(B>>64);
  int q=p*(1+tap);
  if(q>P)return;
  U m=q==128?~U(0):(U(1)<<q)-1;
  U b=tap?(B|(B<<p)):B;
  U a=tap?(A|(A<<p)):A;
  U c=primitive(b)&m;
  f(State{c,c|a,q,lev+1});
  if(!tap){
    c^=m;f(State{c,c|a,q,lev+1});
  }
 }
 bool operator==(const State&o)const{return p==o.p&&A==o.A&&B==o.B;}
 State canon()const{
   U a=A,b=B,u=a,v=b;
   U m=p==128?~U(0):(U(1)<<p)-1;
   for(int i=1;i<p;i++){
     a=(a>>1)|((a&1)<<(p-1));
     b=(b>>1)|((b&1)<<(p-1));
     if(a<u||a==u&&b<v)u=a,v=b;
   }
   return State{u,v,p,lev};
 }
};
struct Hash{size_t operator()(const State&s)const{return V(s.A)^V(s.A>>64)^V(s.B*0x9e3779b97f4a7c15ull)^V(s.B>>64);}};
int main(int argc,char**argv){
 P=atoi(argv[1]);int Q=atoi(argv[2]);
 unordered_set<State,Hash>seen;
 vector<State>q={{0,0,1,0}};
 seen.insert(q[0]);
 V n[129]={},d[129]={},m[129]={},dups=0;
 int l=-1;
 for(size_t i=0;i<q.size()&&q.size()<=Q;i++){
  State s=q[i];
  n[s.p]++;d[s.p]+=s.lev;m[s.p]=s.lev;
  if(s.lev!=l){l=s.lev;if(l<12||l%100==0)cerr<<l<<" "<<q.size()<<" "<<q.size()-i<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;}
  s.children([&](State v){
   auto x=v.canon();
   if(seen.insert(x).second)q.push_back(x);else dups++;
  });
 }
 for(int p=1;p<=P;p*=2)cout<<p<<" "<<n[p]<<" "<<m[p]<<" "<<double(d[p])/n[p]<<endl;
 cout<<"dups "<<dups<<" total "<<q.size()<<endl;
}
