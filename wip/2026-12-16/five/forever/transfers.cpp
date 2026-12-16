#define main oldmain
#include "orbits.cpp"
#undef main
int D,sz,tail;vector<int>A,B;int ai[32],bi[32],S[18];
vector<int>idx,lo,stackt;vector<uint8_t>live;
int cnt=0,top=0,cc=0,edges=0;ll eligible=0,cycles=0;
string alphabet(int a){string s;for(int i=0;i<5;i++)if(a&(1<<i))s+='0'+i;return s;}
int in(int l,char a){return (l>>(a-'0'))&1;}
int acode(string_view s){int x=0;for(char c:s)x=x*5+c-'0';return S[s.size()]+x;}
string aword(int x){int n=D;while(S[n]>x)n--;x-=S[n];string w(n,'0');while(n){w[--n]+=x%5;x/=5;}return w;}
string step(int p,string_view c){string y;for(char d:c)if(d=='3')p=(p+1)%5;else if(d=='4'){y+='0'+(p+2)%5;y+='0'+(p+3)%5;}else y+='0'+(p+"021"[d-'0']-'0')%5;return y;}
struct State{int a,b;string w;int code(){return (ai[a]*B.size()+bi[b])*tail+acode(w);}};
State unpack(int id){int h=id/tail;return {A[h/B.size()],B[h%B.size()],aword(id%tail)};}
struct Out{int v,p,q;};
int forward(State&t,Out*z){int n=count(t.w.begin(),t.w.end(),'3'),k=0;
 for(int p=0;p<5;p++){int q=(p+n)%5,a=go[t.a][p],b=go[t.b][q];if(ai[a]<0||bi[b]<0)continue;
  string y=step(p,t.w);int j=0,h=y.size();while(j<h&&in(a,y[j]))j++;while(h>j&&in(b,y[h-1]))h--;
  if(j==h||h-j>D)continue;
  State u{a,b,y.substr(j,h-j)};z[k++]={u.code(),p,q};
 }return k;}
void visit(int x){idx[x]=lo[x]=++cnt;live[x]=1;stackt.push_back(x);State u=unpack(x);Out z[5];int n=forward(u,z);bool self=false;
 for(int j=0;j<n;j++){int v=z[j].v;if(v==x)self=true;if(!idx[v]){visit(v);lo[x]=min(lo[x],lo[v]);}else if(live[v])lo[x]=min(lo[x],idx[v]);}
 if(idx[x]==lo[x]){++cc;vector<int>a;bool show=false;
  int y;do{y=stackt.back();stackt.pop_back();live[y]=0;lo[y]=idx[x];a.push_back(y);}while(y!=x);
  if(a.size()==1&&!self)return;
  cycles++;
  for(int k:a){auto s=unpack(k);n=forward(s,z);for(int j=0;j<n;j++){auto[v,p,q]=z[j];if(lo[v]==idx[x]&&p!=q)show=true;}}
  if(show){top++;if(top>1500)return;cout<<"component "<<x<<" "<<a.size()<<"\n";
   for(int k:a){auto s=unpack(k);n=forward(s,z);for(int j=0;j<n;j++){auto[v,p,q]=z[j];if(lo[v]==idx[x]){cout<<"edge "<<k<<" "<<v<<" "<<p<<q<<" "<<alphabet(s.a)<<" "<<alphabet(s.b)<<" "<<s.w<<"\n";edges++;}}}cout<<flush;}
 }
}
vector<vector<int>>groups{{0},{1,2,4},{3,5,6,18},{7,19,22},{23}};
int main(int argc,char**argv){init();D=atoi(argv[1]);A=groups[atoi(argv[2])];B=groups[atoi(argv[3])];memset(ai,-1,sizeof(ai));memset(bi,-1,sizeof(bi));for(int i=0;i<A.size();i++)ai[A[i]]=i;for(int i=0;i<B.size();i++)bi[B[i]]=i;
 for(int i=0;i<=D;i++)S[i+1]=S[i]+b5[i];tail=S[D+1];sz=tail*A.size()*B.size();idx.resize(sz);lo.resize(sz);live.resize(sz);
 for(int j=1;j<tail;j++){auto w=aword(j);for(int a:A)if(!in(a,w[0]))for(int b:B)if(!in(b,w.back())){int x=(ai[a]*B.size()+bi[b])*tail+j;eligible++;if(!idx[x])visit(x);}}
 cerr<<"D="<<D<<" side="<<argv[2]<<argv[3]<<" n="<<eligible<<" cycles="<<cycles<<" active="<<top<<" edges="<<edges<<endl;}
