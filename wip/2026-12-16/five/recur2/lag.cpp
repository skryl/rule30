#include<bits/stdc++.h>
using namespace std;
int K,M,CAP,REV,GO,START=2;
int masks[][4]={{0},{1,2,4},{3,5,6,18},{7,19,22},{23}};
auto has=[](int a,unsigned char c){return bool((a>>(c-'0'))&1);};
string emit[5][5];int z[5][5];
int shift(int a,int p){int b=0;for(int d=0;d<5;d++)if(a&(1<<d))for(auto c:emit[p][d])b|=1<<(c-'0');return b;}
int need[32];
struct Win{string seq;int a,b;int change[5];};
vector<Win>W;map<pair<int,string>,int>ID;
void gen(int a,int b,string s){
 if(s.size()==K){ID[{a,s}]=W.size();W.push_back({s,a,b});return;}
 for(int p=0;p<5;p++){int c=shift(b,p);if(need[c])gen(a,c,s+char('0'+p));}
}
long long limit,seen,loops,hits,full,tries;
struct State{int id;string w;};
vector<State>A;
int next(State&s){
 auto&u=W[s.id];int p=u.seq[0]-'0';string y;for(char c:s.w){y+=emit[p][c-'0'];p=z[p][c-'0'];}
 int j=u.change[p];if(j<0)return -1;
 auto&v=W[j];int a=0,b=y.size();while(a<b&&has(v.a,y[a]))a++;while(b>a&&has(v.b,y[b-1]))b--;
 if(a==b||b-a>CAP)return -1;
 s.id=j;s.w=y.substr(a,b-a);return (a+y.size()-b);
}
set<pair<string,string>>sent;
void probe(int i,string w){
 State s{i,w};A.clear();
 for(int j=0;j<300;j++){
  tries++;A.push_back(s);if(next(s)<0)return;
  if(s.w.size()<w.size()||(s.w.size()==w.size()&&tie(s.id,s.w)<tie(i,w)))return;
  if(s.id==i&&s.w==w){
   loops++;
   string r;int shed=0;
   for(auto q:A){r+=W[q.id].seq[0];shed+=next(q);}
   if(!shed||r.find_first_not_of(r[0])==string::npos)return;
   if(!sent.insert({r,w}).second)return;
   hits++;int d=gcd(K,j+1);if(d==1)full++;
   cout<<"l "<<GO<<" "<<REV<<" "<<K<<" "<<j+1<<" "<<d<<" "<<W[i].a<<" "<<r<<" "<<w<<" "<<shed<<endl;return;
  }
  for(int h=max(0,j-6);h<=j;h++)if(A[h].id==s.id&&A[h].w==s.w)return;
 }
}
void go(int k){
 K=k;ID.clear();W.clear();A.reserve(321);hits=full=loops=seen=tries=0;
 for(int a:masks[GO])if(a)gen(a,a,"");
 for(auto&v:W)for(int p=0;p<5;p++){
  int a=shift(v.a,v.seq[0]-'0');auto t=ID.find({a,v.seq.substr(1)+char('0'+p)});
  v.change[p]=t==ID.end()?-1:t->second;
 }
 vector<int>pot[5][5][5];
 for(int id=0;id<W.size();id++){auto&v=W[id];for(int x=0;x<5;x++)if(!has(v.a,x+'0'))for(int y=0;y<5;y++)if(!has(v.b,y+'0'))for(int n=0;n<5;n++)if(v.change[(v.seq[0]-'0'+n)%5]>=0)pot[x][y][n].push_back(id);}
 long long best=0;for(int n=1;n<=M;n++){
  int b=pow(5,n);if(b*W.size()>limit&&n>1)break;
  best=n;
  for(int j=0;j<b;j++){
   string w(n,'0');int x=j;for(char&c:w){c+=x%5;x/=5;}
   int cnt=(count(w.begin(),w.end(),'3')*(REV?4:1))%5;
   auto&a=pot[w.front()-'0'][w.back()-'0'][cnt];
   for(int id:a){seen++;probe(id,w);}
  }
 }
 cerr<<"G="<<GO<<" R="<<REV<<" K="<<K<<" paths="<<W.size()<<" n="<<best<<" seeds="<<seen<<" tries="<<tries<<" loops="<<loops<<" hits="<<hits<<" full="<<full<<endl;
}
int main(int argc,char**argv){
 GO=atoi(argv[1]);M=atoi(argv[2]);CAP=atoi(argv[3]);limit=atoll(argv[4]);START=atoi(argv[5]);
 for(auto x:masks[GO])if(x)need[x]=1;
 for(REV=0;REV<=1;REV++){
 for(int p=0;p<5;p++)for(int i=0;i<5;i++){
  z[p][i]=(p+(i==3?(REV?4:1):0))%5;
  auto&s=emit[p][i];s.clear();
  if(i!=3)s+=char('0'+(p+"02132"[i]-'0')%5);
  if(i==4){s+=char('0'+(p+3)%5);if(REV)reverse(s.begin(),s.end());}
 }
 for(int k=START;k<=atoi(argv[6]);k++)go(k);
 }
}
