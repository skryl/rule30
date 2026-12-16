#define main ignored
#include "return.cpp"
#undef main
constexpr int D=2041,T=2*D+1;
struct memo{vector<pair<int,int>> routes[4];};
unordered_map<int,memo>REG;
void includePair(int i,int y,int k,const vector<int>&S){
 bool active[T]{};for(int d:S)active[d+D]=true;
 for(int d:S)for(int e:S)if(d<=e&&abs(d+e)<=D&&(d+e==0||active[d+e+D])){
  int ix=(d+D)*T+e+D;
  REG[ix].routes[k].emplace_back(i,y);
 }
}
bool strict=false;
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
 int mode=atoi(argv[1]);int flow=atoi(argv[2]);
 for(int k=0;k<4;k++){
  int h=(k+1)%4;auto&u=W[k];auto&v=W[h];
  for(int i=0;i<L;i++)if(u[i]=='1'){
   int p=(P[k]+i)%5;if(p==3)continue;
   int z=(p==4&&flow?delta[p]+1:delta[p]);
   for(int c=z;c<=delta[p]+(p==4);c++){
    int y=Z[k][i]+c;if((y+P[h])%5!=3)continue;
    vector<int>S;
    for(int d=-D;d<=D;d++)if(d){
     int r=i-5*d,t=y-5*d;if(min(r,t)<0||max(r,t)>=L)continue;
     if(u[r]!='1'||v[t]!='0')continue;
     int m=(Z[k][r]+P[h]+c)%5;if(mode==0?m==3:mode==1?m!=2:false)continue;
     S.push_back(d);
    }
    includePair(i,y,k,S);
   }
  }
 }
 int n=0;for(auto&[p,m]:REG)n+=solve(p,m);
 cerr<<"tried="<<REG.size()<<" found="<<n<<endl;
}
