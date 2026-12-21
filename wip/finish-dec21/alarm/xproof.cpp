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

string best(string w,string v,int N,string name){
 vector<string> dp(w.size()+1);vector<int>cost(w.size()+1,1e6),prev(w.size()+1);cost[0]=0;
 dp[0]=v;
 for(int i=0;i<w.size();i++){
  if(dp[i].size()<4)continue;
  int x=0;
  for(int k=1;k<=N&&i+k<=w.size();k++){
   x|=(w[i+k-1]-48)<<(k-1);
   if(k<2)continue;
   string z=dp[i];
   int skip=max(0,(int)z.size()-4); // accelerated width updates below
   z=piece(k,x,z);
   if(z.size()>dp[i+k].size()||(z.size()==dp[i+k].size()&&cost[i]+1<cost[i+k])){dp[i+k]=move(z);cost[i+k]=cost[i]+1;prev[i+k]=i;}
  }
 }
 ofstream f(name);
 for(int i=w.size();i>0;i=prev[i])f<<i-prev[i]<<" "<<dp[i]<<endl;
 return dp[w.size()];
}

int main(int ac,char**av){
 init();int N=atoi(av[1]);string T,Q,A,B,x,c,d;
 ifstream f("xconstants");f>>T>>Q>>A>>B>>x>>c>>d;
 auto r=[&](string v,int p,int n){
  for(int i=0;i<v.size();i++)if(v[i]!=Q[(i+p)%58])return (int)i;return -1;
 };
 auto show=[&](string w,string v,string name,int p){auto z=best(w,v,N,name);int h=r(z,p,0);cout<<name<<" "<<v.size()<<" "<<h<<" "<<z.size()<<" "<<(h<0?"-":z.substr(h,40))<<endl;return h<0?0:int(z.size())-h;};
 show(c+d,A,"proofAA",18);
 show(c,A,"proofAB",9);
 show(c,B,"proofBA",9);
 ifstream cr("crest");string y,v;
 int i=0;
 while(cr>>y>>v){++i;
  if(i<3)continue;
  int a=show(x,v,"proofX0",4);
  int b=show(x,T+v,"proofX1",4);
  if(a>=A.size()&&b>=B.size())break;
 }
}
