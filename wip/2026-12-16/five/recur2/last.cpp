#include<bits/stdc++.h>
using namespace std;
int P[4]={0,4,2,0},H[4]={2,1,0,1},L=10210,delta[5]={0,2,1,-1,2};
string W[4];int Z[4][10211];
vector<array<int,3>>G[4];
struct edge{int x,y,d;};
bool truth(int n,int a,int e){return !!((n>>(a*e))&1);}
void probe(int step,int N,int strict,int variant){
 vector<int>off;for(int i=0;i<N;i++)off.push_back(5*step*i);
 vector<edge>E[4];int score=0;
 for(int k=0;k<4;k++)G[k].clear();
 for(int k=0;k<4;k++){
  auto&u=W[k];auto c=Z[k];
  for(int x=off.back();x<L;x++){
   if((x+P[k])%5!=3)continue;
   bool ok=true;int d=0;
   for(int s=0;s<N;s++){
    int i=x-off[s];d=d*2+(u[i]-'0');
    if(strict>=1&&((c[i]+off[s]-c[x])%(strict==2?100000:5)))ok=false;
   }
   if(d!=variant||!ok)continue;
   G[k].push_back({x,0,0});
  }
  if(G[k].empty())return;
 }
 for(int k=0;k<4;k++){
  auto&u=W[k];auto c=Z[k];int v=-1,next=(k+1)%4,p=P[k],q=P[next];size_t m=0;
  for(int j=off.back();j<L;j++){
   if(m<G[k].size()&&G[k][m][0]==j){v=j;m++;continue;}
   if(v<0||u[j]!='1')continue;
   int r=(p+j)%5;if(r==3)continue;
   bool ok=true;
   for(int s=1;s<N;s++)if(u[j-off[s]]!='1')ok=false;
   if(!ok)continue;
   for(int a=0;a<=int(r==4);a++){
    int f=delta[r]+a;
    bool h=true;int hot=-1;
    for(int s=0;s<N;s++){
     int y=c[j-off[s]]+off[s]+f;
     bool b=(variant>>(N-1-s))&1;
     if(b){if(hot!=-1&&hot!=y)h=false;hot=y;}
     if(((q+y)%5==3)!=b)h=false;
    }
    if(!h||hot<0||(r==4&&a==0))continue;
    auto t=lower_bound(G[next].begin(),G[next].end(),array<int,3>{hot,0,0});
    if(t==G[next].end()||(*t)[0]!=hot)continue;
    E[k].push_back({j,hot,v});
   }
  }
  if(E[k].empty())return;
 }
 int x=0;
 vector<edge>route;
 for(int j=0;j<800;j++){
  int k=j%4;auto*b=&E[k][0];int best=INT_MAX;
  for(auto &e:E[k])if(e.x>x&&e.y<best){b=&e;best=e.y;}
  if(best==INT_MAX)return;
  route.push_back(*b);if(k==3&&j>=7&&route[j-4].y==best){
   cout<<strict<<" v"<<variant<<" step"<<step<<" count"<<N;
   for(int a=j-3;a<=j;a++)cout<<" "<<route[a-1].y<<"->"<<route[a].x<<":"<<route[a].y;
   cout<<endl;return;
  }
  x=best;
 }
}
int main(){
 for(int k=0;k<4;k++){cin>>W[k];for(int i=0;i<L;i++)Z[k][i+1]=Z[k][i]+(W[k][i]=='1'?((P[k]+i)%5==3?1:5):0);}
 for(int n=3;n>=3;n--)for(int s=2;s>=0;s--)for(int d=1;d<=L/(5*(n-1));d++)for(int v=1;v<(1<<n)-1;v++)probe(d,n,s,v);
}
