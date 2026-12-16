#define main ignored
#include "return.cpp"
#undef main
constexpr int D=2041,T=2*D+1;
struct memo{vector<pair<int,int>> routes[4];};
unordered_map<int,memo>REG;
int solve(int p,memo&m){
 int x=0;int r=-1;
 array<pair<int,int>,4>path;
 for(int a=0;a<100;a++){
  r=x;
  for(int k=0;k<4;k++){
   auto&v=m.routes[k];int y=INT_MAX;for(auto [i,b]:v)if(i>x&&b<y){y=b;path[k]={i,b};}
   if(y==INT_MAX)return 0;x=y;
  }
  if(x==r){
   cout<<"pair "<<p/T-D<<" "<<p%T-D<<" "<<r;
   for(auto [a,b]:path)cout<<"->"<<a<<":"<<b;
   cout<<endl;return 1;
  }
 }
 abort();
}
int main(int argc,char**argv){
 for(int k=0;k<4;k++){cin>>W[k];for(int i=0;i<L;i++)Z[k][i+1]=Z[k][i]+(W[k][i]=='1'?((P[k]+i)%5==3?1:5):0);}
 int mode=atoi(argv[1]);int flex=atoi(argv[2]);
 for(int k=0;k<4;k++){
  int h=(k+1)%4;auto&u=W[k];auto&v=W[h];
  for(int i=0;i<L;i++)if(u[i]=='1'){
   int p=(P[k]+i)%5;if(p==3)continue;
   int c=delta[p];
   int y=Z[k][i]+c-k%2;if((y+P[h])%5!=3||y<=0||y+1>=L)continue;
   if(v[y-1+k%2]!='0'||v[y+k%2]!='1')continue;
   vector<int>on,off0,off1;
   for(int d=-D;d<=D;d++)if(d){
    int r=i-5*d,t=y-5*d;if(min(r,t)<1||max(r,t)>=L-1)continue;
    if(u[r]=='1'&&Z[k][r]+c==t+(1-k%2)&&v[t-k%2]=='0'&&v[t+1-k%2]=='1')on.push_back(d);
    if((u[r]=='1'||flex)&&v[t]=='0'){
      if(v[t-1]=='0'){
       if(mode==1||mode==0&&u[r]=='1'&&Z[k][r]+c==t-1||mode==2)off0.push_back(d);
      }
      if(v[t+1]=='0'&&u[r]=='1'&&Z[k][r]+c==t)off1.push_back(d);
    }
   }
   if(on.empty())continue;
   cerr<<k<<" "<<i<<" "<<y<<" n="<<on.size()<<endl;
   bool has[T]{};for(int d:off0)has[d+D]=1;
   for(int d:on){
    if(mode==3){
     REG[(d+D)*T+D].routes[k].emplace_back(i,y);continue;}
    for(int e:off0)if(abs(d+e)<=D&&has[d+e+D]){
     REG[(d+D)*T+e+D].routes[k].emplace_back(i,y);
    }
   }
  }
 }
 int n=0;for(auto&[p,m]:REG)n+=solve(p,m);
 cerr<<"tried="<<REG.size()<<" found="<<n<<endl;
}
