#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
const string T="00001212020212121212121220122";
const int P=29;
U plates[2][P];
string rot(int p,int n){string s;for(int i=0;i<n;i++)s+=T[(p+i)%P];return s;}
int sizes[]={59,35};
int tick(int x,int q,int m){return (x^((x<<1)|(x<<2)|((1<<q)-1)))&m;}
int endt(int x,int n){return min(x>>(n-2),2);}
vector<int> legal[81];
void init(){
 for(int x=0;x<1024;x++){
  int u=x,v=0;for(int i=0;i<4;i++){v=3*v+endt(u,10);u=tick(u,0,1023);}
  auto &a=legal[v];int q=endt(u,10);if(find(a.begin(),a.end(),q)==a.end())a.push_back(q);
 }
 for(int i:{0,1}){
  U z=0,y=i?0x6e5a9ca00ULL:0xe3d4ef7e573d80ULL;int w=sizes[i];U m=(U(1)<<w)-1;
  for(int k=0;k<w;k++)z=(z<<1)|(y>>k&1);
  for(int p=0;p<P;p++){plates[i][p]=z;z=(z^((z<<1)|(z<<2)|((1ULL<<(T[p]-48))-1)))&m;}
  assert(z==plates[i][0]);
 }
}
string tail(int n,int x,int p){
 int mask=(1<<n)-1;
 vector<int>v={128*x+p},w;string r;
 for(int t=0;t<32;t++){
  if(t>=n/2){
   w.clear();for(int d:v)for(int q:legal[d&127])w.push_back((tick(d>>7,q,mask)<<7)|(((d&127)*3+q)%81));
   sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());v.swap(w);
   if(v.size()>128)break;
  }
  int c=-1;
  for(int d:v){
   int a=d>>7;for(int j=0;j<min(t,n/2-1);j++)a=tick(a,0,mask);
   int h=endt(a,n);if(c<0)c=h;else if(c!=h)return r;
  }
  if(c<0)break;r+=48+c;
 }
 return r;
}
unordered_map<unsigned,string>cache;
string piece(int n,int x,string a){
 int p=0;for(int i=a.size()-4;i<a.size();i++)p=p*3+a[i]-48;
 int mask=(1<<n)-1;
 for(auto &c:a){
  int i=c-48;c=48+endt(x,n);x=tick(x,i,mask);
 }
 unsigned k=(((1<<n)|x)<<7)|p;
 auto it=cache.find(k);if(it==cache.end())it=cache.emplace(k,tail(n,x,p)).first;
 return a+it->second;
}
struct Node{int p,t;string v;};
int W=14,keep=100;
Node go(int i,Node a,U c=0,bool pref=true){
 if(pref){
   a.p=(a.p+25)%P;a.t-=4;a.v=rot(a.p,4)+a.v;
 }
 int m=sizes[i],q=(a.p+1-i)%P;
 U x=plates[i][a.p]^c;
 string st[60];st[0]=a.v;
 for(int j=0;j<=m-2;j++){
   if(st[j].size()<4)continue;
   for(int h=2;h<=min(m-j,W);h++){
    if(j+h==m-1)continue;
    string r=piece(h,(x>>j)&((1<<h)-1),st[j]);
    if(r.size()>st[j+h].size())st[j+h]=move(r);
   }
 }
 a.v=st[m];
 for(int h=0;h<a.v.size();h++)if(a.v[h]!=T[(q+h)%P])return Node{(q+h)%P,a.t+h,a.v.substr(h,keep)};
 return Node{-1,0,""};
}

struct Edge{int v,t;};using T2=array<Edge,2>;
vector<Node>A;
vector<T2>E;
map<string,int>D;
int add(Node a){
 a.v=a.v.substr(0,keep);
 auto q=D.emplace(char(48+a.p)+a.v,A.size());
 if(q.second)A.push_back(a);
 return q.first->second;
}
const string f0="21212121212200",f1="12202122121202020";
bool has(int i,string x){return A[i].p==1&&A[i].v.rfind(x,0)==0;}
Edge advance(int i,int b){
 if(i<0)return {-1,0};
 while(i>=E.size())E.push_back(T2{Edge{-2,0},Edge{-2,0}});
 if(E[i][b].v==-2){
    auto z=go(b,A[i]);
    E[i][b]={z.p<0?-1:add({z.p,0,z.v}),z.t};
 }
 return E[i][b];
}
struct Pair{int a,b,c;string w;};
int hits=0;
bool track(Node v,Node u,string prefix,int id,int p){
 if(v.p<0||u.p<0)return false;
 vector<Pair>Q={{add({v.p,0,v.v}),add({u.p,0,u.v}),u.t-v.t,prefix}};
 set<tuple<int,int,int>> seen;
 for(int j=0;j<Q.size();j++){
   auto [a,b,c,w]=Q[j];
   if(!seen.emplace(a,b,c).second)continue;
   if(abs(c)>85||a<0||b<0||(a==b&&c==0)||w.size()>22)continue;
   bool okf=c==0 && ((has(a,f0)&&has(b,f1))||(has(a,f1)&&has(b,f0)));
   bool okm=abs(c)==29 &&has(a,"2121")&&has(b,"2121");
   if(okf||okm){
     cout<<"HIT "<<id<<" "<<p<<" "<<w<<" "<<c<<" "<<(okf?"F":"M")<<" "<<A[a].v<<" "<<A[b].v<<endl;
     hits++;return true;
   }
   for(int x=0;x<2;x++){
    auto A0=advance(a,x),B0=advance(b,x);
    Q.push_back({A0.v,B0.v,c+B0.t-A0.t,w+char('0'+x)});
   }
 }
 return false;
}
int main(int argc,char**argv){
 init(); W=argc>1?atoi(argv[1]):12; keep=argc>2?atoi(argv[2]):25;
 string l,r;int id=0;
 while(cin>>l>>r){
  for(int p=0;p<29;p++){
   bool hit=false;
   for(int x=0;x<2;x++){
    auto a=go(x,{p,0,l},0,false),b=go(x,{p,0,r},0,false);
    if(track(a,b,string(1,char('0'+x)),id,p)){hit=true;break;}
   }
   if(hit) break;
  }
  if(!(id%100))cerr<<id<<" "<<A.size()<<" "<<hits<<endl;
  ++id;
 }
}
