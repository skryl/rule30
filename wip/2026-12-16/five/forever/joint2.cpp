#include<bits/stdc++.h>
using namespace std;
using ll=long long;
struct Rule{int next=-1,q=-1;};
struct Vertex{int a,b;string c;Rule step[5];};
vector<Vertex>V;int N;map<pair<int,int>,int>ids;
int id(int fr,int v){auto[it,b]=ids.emplace(make_pair(fr,v),V.size());if(b)V.emplace_back();return it->second;}
void read(string name,int f){ifstream in(name);string line;while(getline(in,line)){istringstream s(line);string tag,c,l,r,z;int i,j;s>>tag;if(tag!="edge")continue;s>>i>>j>>z>>l>>r>>c;int a=id(f,i),b=id(f,j);auto&x=V[a];x.a=stoi("1"+l);x.b=stoi("1"+r);x.c=c;x.step[z[0]-'0']={b,z[1]-'0'};}}
int shift(int m,int p){int a=0;do{int d=m%10;m/=10;int x=(p+(d==0?0:d==2?1:2))%5;if(x==3)return -1;a|=1<<x;if(d==4){x=(p+3)%5;if(x==3)return -1;a|=1<<x;}}while(m);int b=0;for(int x=0;x<5;x++)if(a&(1<<x))b=10*b+x;return b;}
vector<int>indexv,low,st;vector<char>open,member;int cnt,cc,live;
inline bool match(int a,int b){return true;}
void dfs(int k){indexv[k]=low[k]=++cnt;open[k]=1;st.push_back(k);int a=k/N,b=k%N;bool self=false;
 for(auto[u,q]:V[a].step)if(u>=0){auto[v,r]=V[b].step[q];if(v<0||!match(u,v))continue;int j=u*N+v;if(j==k)self=true;if(!indexv[j]){dfs(j);low[k]=min(low[k],low[j]);}else if(open[j])low[k]=min(low[k],indexv[j]);}
 if(low[k]==indexv[k]){bool good=self||st.back()!=k;cc+=good;int y;do{y=st.back();st.pop_back();open[y]=0;if(good){member[y]=1;live++;low[y]=k;}}while(y!=k);}}
vector<vector<int>>cand;
ll loops[80]={},tried[80]={},hits[80]={};int minw,maxw,tlim;
struct Frame {vector<int>v;int p;};
vector<Frame>path;
void run(vector<int>v,int p){int n=v.size();loops[n]++;path.clear();for(int t=0;t<tlim;t++){
 for(int i=0;i<t;i++)if(path[i].p==p&&path[i].v==v){bool nontr=false;for(int m=i;m<t;m++)for(auto x:path[m].v)if(V[x].c.find('3')!=string::npos)nontr=true;if(!nontr)return;hits[n]++;if(hits[n]<20){cout<<"HIT "<<n<<" "<<t-i<<"\n";for(int j=i;j<t;j++){auto&w=path[j];cout<<w.p;for(auto a:w.v)cout<<" "<<V[a].a<<"-"<<V[a].c;cout<<" "<<V[w.v.back()].b<<"\n";}cout<<flush;}return;}
 path.push_back({v,p});int j=0;for(auto&x:v){auto[y,q]=V[x].step[p];if(y<0)return;x=y;p=q;if(j&& !member[v[j-1]*N+y])return;j++;}if(V[v[0]].step[p].next<0||!member[v.back()*N+V[v[0]].step[p].next])return;
 }}
ll cap;
void build(vector<int>&v,int p,int u,int q){int n=v.size();if(++tried[n]>cap)return;int b=v.back();if(n>=minw&&member[b*N+u]&&V[u].step[q].next>=0){run(v,p);}
 if(n>=maxw||tried[n+1]>cap)return;for(int j:cand[b]){auto[y,r]=V[j].step[q];if(y<0||tried[n+1]>cap)continue;v.push_back(j);build(v,p,u,r);v.pop_back();}}
int main(int argc,char**argv){minw=atoi(argv[1]);maxw=atoi(argv[2]);tlim=atoi(argv[3]);cap=atoll(argv[4]);for(int i=5;i<argc;i++)read(argv[i],i);N=V.size();cerr<<"N="<<N<<endl;assert(N<10700);
 indexv.resize(N*N);low.resize(N*N);open.resize(N*N);member.resize(N*N);cand.resize(N);for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(match(i,j)&&!indexv[i*N+j])dfs(i*N+j);
 cerr<<"CC="<<cc<<" live="<<live<<endl;
 vector<int>flag(N*N);int actual=0;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(member[i*N+j]){
 int c=low[i*N+j];for(int p=0;p<5;p++){auto[u,q]=V[i].step[p];if(u<0)continue;auto[v,r]=V[j].step[q];if(v>=0&&member[u*N+v]&&low[u*N+v]==c)flag[c]|=(p!=q)+2*(q!=r);}}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(member[i*N+j]){if(flag[low[i*N+j]]==3){cand[i].push_back(j);actual++;}else member[i*N+j]=0;}
 cerr<<"actual="<<actual<<endl;
 int density=0;for(int i=0;i<N;i++)density+=cand[i].size()>0;cerr<<"density="<<density<<endl;
 for(int i=0;i<N;i++)for(int p=0;p<5;p++){auto[u,q]=V[i].step[p];if(u<0)continue;vector<int>v{i};build(v,p,u,q);}
 for(int n=1;n<=maxw;n++)cerr<<"width="<<n<<" tried="<<tried[n]<<" loops="<<loops[n]<<" hits="<<hits[n]<<endl;}
