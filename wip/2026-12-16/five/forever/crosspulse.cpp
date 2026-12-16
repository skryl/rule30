#include<bits/stdc++.h>
using namespace std;
int D,b5[14]={1},pre[14]={};string pref,target;
string decode(int k){int n=D;while(pre[n]>k)n--;k-=pre[n];string w(n,'0');while(n){w[--n]+=k%5;k/=5;}return w;}
int encode(string_view w){int v=0;for(auto c:w)v=v*5+c-'0';return pre[w.size()]+v;}
string send(int &p,const string&w){string y;y.reserve(w.size()+8);for(char d:w)if(d=='3')p=(p+1)%5;else if(d=='4'){y+='0'+(p+2)%5;y+='0'+(p+3)%5;}else y+='0'+(p+"021"[d-'0']-'0')%5;return y;}
struct Node{int y[5],k=0;int idx=0,lo=0;bool st=false;};vector<Node>V;vector<int>id,code,stackv;int cnt=0,cc=0,active=0,largest=0;
void visit(int x){auto&u=V[x];u.idx=u.lo=++cnt;u.st=true;stackv.push_back(x);for(int y:u.y){if(!y)continue;if(!V[y].idx){visit(y);u.lo=min(u.lo,V[y].lo);}else if(V[y].st)u.lo=min(u.lo,V[y].idx);}
 if(u.idx!=u.lo)return;bool all=pref!=target;int head=stackv.size();do{int z=stackv[--head];all|=V[z].k!=0;V[z].st=false;V[z].lo=u.idx;}while(stackv[head]!=x);
 if(all){int n=stackv.size()-head;bool self=n>1;for(int j:u.y)if(j==x)self=true;if(self){cc++;active+=n;largest=max(largest,n);
  for(int j=head;j<stackv.size();j++){int a=stackv[j];auto&t=V[a];auto w=decode(code[a]);for(int i=0;i<5;i++)if(t.y[i]&&V[t.y[i]].lo==u.idx)cout<<"edge "<<a<<" "<<t.y[i]<<" "<<i<<(i+t.k)%5<<" 0 0 "<<w<<"\n";}
 }}stackv.resize(head);}
int main(int argc,char**argv){pref=argv[1];D=atoi(argv[2]);target=argv[3];for(int j=0;j<=D;j++){pre[j+1]=pre[j]+b5[j];b5[j+1]=b5[j]*5;}id.resize(pre[D+1]);code.push_back(0);for(int k=1;k<pre[D+1];k++){auto w=decode(k);int z=0;bool ok=true;
 for(char a:pref){int q=a-'0';w=send(q,w);if(q!=target[z++]-'0'||w.empty()){ok=false;break;}}
 if(ok){id[k]=code.size();code.push_back(k);}}
 V.resize(code.size());for(int i=1;i<V.size();i++){
 auto w=decode(code[i]);for(char a:pref){int p=a-'0';w=send(p,w);}
 if(w.empty())continue;auto&s=V[i];s.k=count(w.begin(),w.end(),'3')%5;
 int p=0;auto u=send(p,w);if(u.empty()||u.size()>D)continue;for(int j=0;j<5;j++){
 s.y[j]=id[encode(u)];for(auto&c:u)c='0'+(c-'0'+1)%5;
 }}
 for(int x=1;x<V.size();x++)if(!V[x].idx)visit(x);
 cerr<<pref<<" D="<<D<<" valid="<<V.size()<<" cc="<<cc<<" active="<<active<<" largest="<<largest<<endl;}
