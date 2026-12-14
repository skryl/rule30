#include <bits/stdc++.h>
using namespace std;
struct E{
 using u=unsigned long long;
 int f[2][27],y[2][27],c[27],C[5]={18,6,20,23,17};
 vector<array<int,2>> nxt;
 vector<int> end;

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

 static constexpr int N=15;
 const int targets[N][2]={{160,245},{68,238},{80,250},{136,221},{120,114},{216,120},{228,177},{228,78},{228,180},{228,108},{228,181},{228,110},{180,110},{228,122},{216,114}};
 bool active[256]={};int cnt[256]={},found[N]={};
 int code(u w,int n){
  State s;for(int j=0;j<n;j++){
   int x=w&1;w>>=1;
   for(int i=0;i<4;i++){
    int q=s.lo[i];s.hi[i]=nxt[s.hi[i]][y[x][q]];s.lo[i]=f[x][q];
   }
  }
  int a=0;for(int i=0;i<4;i++){
   if(s.lo[i]!=6||end[s.hi[i]]<1)return -1;
   a|=vectorMap(end[s.hi[i]])<<(2*i);
  }
  return a;
 }
 void init(){for(int i=0;i<N;i++)active[targets[i][0]]=1;}
 int rank[256],NAND=228;
 int cover[256][256]={},total=0;
 void info(){
  for(int i=0;i<256;i++){
    int v=0;for(int j=0;j<8;j+=2)v|=1<<(i>>j&3);
    rank[i]=__builtin_popcount(v);
  }
 }
 void record(int code0,int n,u w){
  ++cnt[code0];
  if(rank[code0]<3)return;
  State left;
  for(int j=0;j<n;j++){
   if(!(w>>j&1)){
    State alt=left;
    for(int l=j;l<n;l++){
      int x=(w>>l&1)^(j==l);
      for(int i=0;i<4;i++){
       int q=alt.lo[i];alt.hi[i]=nxt[alt.hi[i]][y[x][q]];alt.lo[i]=f[x][q];
      }
    }
    int c=0;
    for(int i=0;i<4;i++){
     if(alt.lo[i]!=6||end[alt.hi[i]]<1){c=-1;break;}
     c|=vectorMap(end[alt.hi[i]])<<(2*i);
    }
    if(c>=0&&c!=code0&&rank[c]>=3&&!cover[code0][c]++){
     cout<<code0<<" "<<c<<" "<<j<<" "<<show(w,n)<<"\n";
     total++;
    }
   }
   int x=w>>j&1;
   for(int i=0;i<4;i++){
    int q=left.lo[i];left.hi[i]=nxt[left.hi[i]][y[x][q]];left.lo[i]=f[x][q];
   }
  }
 }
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
   record(s4,n,w);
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
int main(int argc,char**argv){
 E h;h.info();h.limit=atoi(argv[1]);h.go(E::State(),0,0);
 int m=0;for(int i=0;i<256;i++){m+=h.cnt[i];if(h.cnt[i]&&h.active[i])cerr<<i<<":"<<h.cnt[i]<<" ";}cerr<<" count "<<m<<"\n";
}
