#include<bits/stdc++.h>
using namespace std;
int k,m,K,M,h,pw[16]={1},pre[16]={0},nxt[5][5];
string raw[5][5];
string tx(int&q,const string&w){
 string y;
 for(char c:w){int a=c-'0'; y+=raw[q][a];q=nxt[q][a];}
 return y;
}
string show(int p){string w;for(int i=0;i<k;i++){w+='0'+p%5;p/=5;}return w;}
int code(const string&w){int x=0;for(char a:w)x=x*5+(a-'0')+1;return x;}
string num(int x){string w;while(x){x--;w+='0'+x%5;x/=5;}reverse(w.begin(),w.end());return w;}
int rot(int p){return p/5+(p%5)*(K/5);}
struct step{int q,delta;};
vector<array<step,5>>E;
vector<array<string,5>>L;
vector<unsigned char>A;
vector<int>ok;
int act(int p,int w){auto u=num(w);for(auto c:u)p=E[p][c-'0'].q;return p;}
bool feasible(int p,int w){
 int q=p;string y=num(w);int start=p;
 for(int j=0;j<h;j++){int a=start%5;y=tx(a,y);start=rot(start);if(y.size()>1940)return false;}
 int at[2048];bool good[2048];fill_n(good,y.size()+1,false);good[0]=true;at[0]=start;
 for(int j=0;j<(int)y.size();j++)at[j+1]=E[at[j]][y[j]-'0'].q;
 int end=act(p,w);for(int j=0;j<h;j++)end=rot(end);
 if(at[y.size()]!=end)return false;
 for(int i=0;i<(int)y.size();i++)if(good[i]){
  int s=at[i]*M,c=0;
  for(int j=i;j<min(i+m,(int)y.size());j++){
   c=c*5+(y[j]-'0')+1;
   if(A[s+c])good[j+1]=true;
  }
  if(good[y.size()])return true;
 }
 return good[y.size()];
}
void prep(){
 for(int i=1;i<14;i++)pw[i]=pw[i-1]*5,pre[i]=pre[i-1]+pw[i-1];
 K=pw[k];M=pre[m+1];E.resize(K);L.resize(M);
 for(int p=0;p<5;p++)for(int i=0;i<5;i++){
  nxt[p][i]=(p+(i==3))%5;
  if(i!=3)raw[p][i]+=char('0'+(p+"02132"[i]-'0')%5);
  if(i==4)raw[p][i]+=char('0'+(p+3)%5);
 }
 for(int w=1;w<M;w++){
  auto y=num(w);for(int a=0;a<5;a++){int q=a;L[w][a]=tx(q,y);}
 }
 for(int p=0;p<K;p++)for(int r=0;r<5;r++){
  string w(1,'0'+r);int a=p,q=0;
  for(int j=0;j<k;j++){
   int x=a%5;a/=5;w=tx(x,w);q+=x*pw[j];
  }
  E[p][r]={q,(int)count(w.begin(),w.end(),'3')-(r==3)};
 }
 A.resize(K*M);
 vector<step>Z(M);
 for(int p=0;p<K;p++){
  Z[0]={p,0};
  for(int w=1;w<M;w++){
   step a=Z[(w-1)/5];auto e=E[a.q][(w-1)%5];e.delta+=a.delta;Z[w]=e;
   if(!(e.delta%5))ok.push_back(p*M+w),A[p*M+w]=1;
  }
 }
}
void trim(){
 for(int n=1;;n++){
  int ct=0;
  for(int i:ok){if(feasible(i/M,i%M))ok[ct++]=i;else A[i]=0;}
  cerr<<ct<<" ";
  if(ct==ok.size())break;
  ok.resize(ct);
 }
 cerr<<endl;
}
vector<vector<int>>G;
vector<int>id,low,com,stk;
vector<bool>in;
int T=0;
void dfs(int x){
 id[x]=low[x]=++T;stk.push_back(x);in[x]=true;
 for(int w:G[x]){int y=w;if(!id[y]){dfs(y);low[x]=min(low[x],low[y]);}
 else if(in[y])low[x]=min(low[x],id[y]);}
 if(low[x]==id[x]){while(1){int a=stk.back();stk.pop_back();in[a]=false;com[a]=x;if(a==x)break;}}
}
void analyze(){
 G.resize(K);id.resize(K);low.resize(K);com.resize(K);in.resize(K);
 for(int i:ok){
 int x=i/M,t=act(x,i%M);
 if(x==t)continue;
 for(int j=0;j<k;j++){
 G[x].push_back(t);x=rot(x);t=rot(t);
 }
}
 for(int p=0;p<K;p++)if(!id[p])dfs(p);
 int states=0,active=0,feedback=0,edges=0;
 for(int i:ok){int p=i/M,w=i%M,q=act(p,w);
 if(com[p]!=com[q])continue;edges++;
 bool actual=com[p]==com[rot(p)]&&p!=rot(p);
 if(p!=q)active++;if(actual)feedback++;
 if(actual||p!=q){
 auto z=num(w);int x=p;string v=z;for(int j=0;j<k;j++){int r=x%5;v=tx(r,v);x=rot(x);}
 cout<<(actual?"loop":"part")<<" "<<show(p)<<" "<<show(q)<<" "<<z<<" "<<v<<" "<<com[p]<<'\n';
 }
}
 cerr<<"states="<<states<<" edges="<<edges<<" active="<<active<<" feedback="<<feedback<<endl;
}
int main(int argc,char**argv){
 k=atoi(argv[1]);m=atoi(argv[2]);h=argc>3?atoi(argv[3]):k;cerr<<"k="<<k<<" m="<<m<<" ";prep();trim();analyze();
}
