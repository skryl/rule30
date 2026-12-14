#include <bits/stdc++.h>
using namespace std;
struct E{
 using u=unsigned long long;
 int f[2][27],y[2][27],c[27],C[5]={18,6,20,23,17};
 vector<array<int,2>> nxt;
 vector<int> end;
 int cnt=0;
 E(){
  int t[2][3]={{0,2,2},{2,0,1}};
  fill(c,c+27,-1);
  for(int i=0;i<5;i++)c[C[i]]=i;
  for(int q=0;q<27;q++)for(int x=0;x<2;x++){
   int b=x,r=0;
   for(int m=1;m<27;m*=3){int h=t[b][(q/m)%3];r+=h*m;b=h==2;}
   y[x][q]=b;f[x][q]=r;
  }
  vector<int> s={(1<<27)-1};
  unordered_map<int,int> idx={{s[0],0}};
  for(int i=0;i<s.size();i++){
   nxt.push_back({0,0});
   end.push_back(__builtin_popcount(s[i])==1?c[__builtin_ctz(s[i])]:-1);
   for(int b=0;b<2;b++){
    int t=0;
    for(int q=0;q<27;q++)if(s[i]>>q&1)t|=1<<f[b][q];
    if(!idx.count(t)){idx[t]=s.size();s.push_back(t);}
    nxt[i][b]=idx[t];
   }
  }
  cerr<<s.size()<<" subsets\n";
 }
 string show(u w,int n){string s;for(int i=0;i<n;i++)s+=char(48+(w>>i&1));return s;}
 int sync(u w,int n){int q=0;for(int i=0;i<n;i++){q=nxt[q][w&1];w>>=1;}return end[q];}

 struct State{
  int lo[4]={18,6,17,20}; // 00,10,01,11
  int hi[4]={};
 };
 int avail[27][256]={},out[27]={};u mask=0;
 void go(State s,int n,u w){
  if(n==limit){
   int p=s.lo[0],s4=0;
   for(int i=0;i<4;i++){
    if(s.lo[i]!=p)goto skip;
    int q=end[s.hi[i]];if(q<1)goto skip;
    int y=vectorMap(q);
    s4|=y<<(2*i);
   }
   if(p!=6)goto skip;
   if(!avail[p][s4]++){out[p]++;cout<<p<<" "<<n<<" "<<s4<<" "<<show(w,n)<<"\n";}
  }
  skip:
  if(n==limit)return;
  for(int x=0;x<2;x++){
    State r;
    for(int i=0;i<4;i++){int q=s.lo[i];r.lo[i]=f[x][q];r.hi[i]=nxt[s.hi[i]][y[x][q]];}
    go(r,n+1,w|(u(x)<<n));
  }
 }
 int vectorMap(int q){return q==1?2:q==2?3:q==3?0:1;}
 int limit=27;
};
int main(int argc,char**argv){E h;h.limit=atoi(argv[1]);h.go(E::State(),0,0);for(int i=0;i<27;i++)cerr<<i<<":"<<h.out[i]<<" ";cerr<<"\n";}
