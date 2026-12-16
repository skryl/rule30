#include<bits/stdc++.h>
using namespace std;
int K,cap,base,steps;
struct Entry{int q;string w;};
vector<array<Entry,5>> tab;
vector<array<int,5>> revtab;
string rev(int x,int n){string p;for(int i=0;i<n;i++){p+=char('0'+x%5);x/=5;}return p;}
int code(const string&s){int x=0;for(auto i=s.rbegin();i!=s.rend();i++)x=x*5+(*i-'0');return x;}
int pw[16]={1};
void prepare(){
 for(int i=1;i<14;i++)pw[i]=pw[i-1]*5;
 base=pw[K];tab.resize(base);revtab.resize(base);
 for(int q=0;q<base;q++)for(int i=0;i<5;i++){
  string p=rev(q,K),w(1,char('0'+i));
  for(char&a:p){
   int u=a-'0';string z;
   for(char d:w){
    switch(d-'0'){
     case 3:u=(u+1)%5;break;
     case 4:z+=char('0'+(u+2)%5);z+=char('0'+(u+3)%5);break;
     default:z+=char('0'+(u+int("021"[d-'0']-'0'))%5);
    }
   }
   a=char('0'+u);w=z;
  }
  tab[q][i]=Entry{code(p),w};revtab[code(p)][i]=q;
 }
}
string fwd(int &p,const string&w,int stop=0){
 deque<char> t(w.begin(),w.end());
 string pass;
 while(t.size()){
  if(pass.size()>=steps||t.size()>cap) return "-";
  int r=t.front()-'0';t.pop_front();pass+=char('0'+r);
  auto&a=tab[p][r];p=a.q;
  for(char c:a.w)t.push_back(c);
 }
 return pass;
}
string bwd(int &p,const string&w){
 deque<char> t(w.begin(),w.end());
 string pass;
 while(t.size()){
  if(pass.size()>=steps||t.size()>cap)return "-";
  int r=t.back()-'0';t.pop_back();pass+=char('0'+r);
  p=revtab[p][r];auto&a=tab[p][r];
  for(auto i=a.w.rbegin();i!=a.w.rend();i++)t.push_front(*i);
 }
 reverse(pass.begin(),pass.end());return pass;
}
int mask(const deque<char>&a){int m=0;for(auto c:a)m|=1<<(c-'0');return m;}
vector<map<int,string>> edges,finals;
vector<int> allow;
int goals=0;
void add(map<int,string>&e,int k,string v){auto a=e.find(k);if(a==e.end()||a->second.size()>v.size())e[k]=v;}
vector<map<int,string>> initial;
enum Reason{NO,PASS,DEAD,LOOP,TRANS};
Reason valid(int q,const deque<char>&u){
 if(allow[q]&&!(mask(u)&~allow[q]))return PASS;
 if(u.size()>450)return NO;
 if(count(u.begin(),u.end(),'3')%5)return NO;
 string s(u.begin(),u.end()),r=s;
 for(int n=0;n<6;n++){
  int a=q;string y;
  for(auto c:r){auto&e=tab[a][c-'0'];a=e.q;y+=e.w;}
  if(a!=q)return NO;
  if(y.empty())return DEAD;
  if(y==r||y==s)return LOOP;
  if(allow[q]){
   bool live=true;for(auto c:y)if(!(allow[q]&(1<<(c-'0')))){live=false;break;}
   if(live)return TRANS;
  }
  r.swap(y);
 }
 return NO;
}
void cross(int q,int i,int j){
 auto &z=tab[q][i];
 int a=q,b=z.q;
 string l; vector<pair<int,string>> in;
 deque<char> h(z.w.begin(),z.w.begin()+j);
 while(h.size()){
  if(l.size()>=steps||h.size()>cap)break;
  if(valid(a,h)){in.emplace_back(a,string(l.rbegin(),l.rend()));break;}
  int r=h.back()-'0';h.pop_back();l+=char('0'+r);
  a=revtab[a][r];auto&e=tab[a][r];
  for(auto d=e.w.rbegin();d!=e.w.rend();d++)h.push_front(*d);
 }
 if(in.empty()&&h.size())return;
 reverse(l.begin(),l.end());
 string f(1,char('0'+i));
 deque<char> t(z.w.begin()+j+1,z.w.end());
 while(t.size()){
  if(f.size()>=steps||t.size()>cap)return;
  if(valid(b,t)){
   if(h.empty())add(finals[a],b,l+f);
   for(auto&[p,w]:in){
    if(p!=b)add(edges[p],b,w+f);
   }
   return;
  }
  int r=t.front()-'0';t.pop_front();f+=char('0'+r);auto&e=tab[b][r];b=e.q;
  for(char c:e.w)t.push_back(c);
 }
 if(a!=b&&h.empty())add(edges[a],b,l+f);
 for(auto&[p,w]:in)add(initial[p],b,w+f);
}
void search(){
 initial.resize(base);edges.resize(base);finals.resize(base);allow.resize(base);
 for(int q=0;q<base;q++){
  string p=rev(q,K);
  
  int m=0;
  for(auto i:{0,1,2,4}){
   int s=1<<i,r=0;
   for(int j=0;j<=4;j++){
    int t=s;
    for(char c:p){
     int u=0,a=c-'0';
     if(t&1)u|=1<<a;if(t&2)u|=1<<((a+2)%5);if(t&4)u|=1<<((a+1)%5);
     if(t&16)u|=(1<<((a+2)%5))|(1<<((a+3)%5));
     t=u;if(t&8)break;
    }
    if(t&8)break;
    if((t&~s)==0){r=s;break;}
    s|=t;
   }
   m|=r;
  }
  if(m){allow[q]=m;goals++;}
 }
 for(int q=0;q<base;q++)for(int i=0;i<5;i++){
  auto&z=tab[q][i];
  for(int j=0;j<z.w.size();j++)if(z.w[j]==char('0'+i))cross(q,i,j);
 }
 int cnt=0,fin=0;
 for(int q=0;q<base;q++){
  for(auto&[r,w]:initial[q])if(q!=r)add(edges[q],r,w);
  for(auto&[r,w]:finals[q])if(q!=r)add(edges[q],r,w);
  cnt+=edges[q].size();fin+=finals[q].size()+initial[q].size();
 }
 cout<<"K="<<K<<" goals="<<goals<<" edges="<<cnt<<" open="<<fin<<endl;
 vector<int> visited(base,-1),prev(base,-1),t;
 for(int a=0;a<base;a++){
  int q=a/5+(a%5)*pw[K-1];
  if(q==a||edges[a].empty())continue;
  t.clear();t.push_back(a);visited[a]=a;
  for(int j=0;j<t.size();j++){
   int p=t[j];
   if(p==q){
    vector<int>way;
    for(int u=q;u!=a;u=prev[u])way.push_back(u);
    reverse(way.begin(),way.end());
    cout<<"path "<<rev(a,K);p=a;
    for(int u:way){
     cout<<" -"<<edges[p][u]<<"-> "<<rev(u,K);
     p=u;
    }
    cout<<endl;break;
   }
   for(auto&[u,w]:edges[p])if(visited[u]!=a){visited[u]=a;prev[u]=p;t.push_back(u);}
  }
 }
}
int main(int argc,char**argv){
 K=atoi(argv[1]);steps=atoi(argv[2]);cap=atoi(argv[3]);prepare();search();
 if(argc>4)for(int i=0;i<base;i++){
  for(auto&[u,w]:edges[i])cout<<"bal "<<rev(i,K)<<" "<<rev(u,K)<<" "<<w<<endl;
  for(auto&[u,w]:initial[i])cout<<"ini "<<rev(i,K)<<" "<<rev(u,K)<<" "<<w<<endl;
  for(auto&[u,w]:finals[i])cout<<"fin "<<rev(i,K)<<" "<<rev(u,K)<<" "<<w<<endl;
 }
}
