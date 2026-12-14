#include<cstdio>
#include<cstdint>
#include<algorithm>
#include<cstdlib>
#include<vector>
using namespace std;using I=uint64_t;
inline I E(I x){return x^((x>>1)|(x>>2));}
int period,maxdepth,maxskip;bool WITHA=false;
I high;
int successes[20]={};int passes=0;int hasupper=0;
struct Cube{vector<I> v;vector<int> vars,side;I gs;int l;};
I run(I x){for(int j=0;j<period;++j)x=E(x);return x;}
void out(const Cube&u,const char*label,int d){
 printf("%s p=%d d=%d low=0x%lx L=%d data",label,period,d,u.gs,u.l);
 for(int j:u.vars)printf(" %d",u.l-j);printf(" side");for(int j:u.side)printf(" %d",u.l-j);printf("\n");fflush(stdout);
}
Cube extend(Cube u,int bit){
 for(auto &p:u.v)p=(p<<1)|bit;
 u.gs=(u.gs<<1)|bit;u.l++;return u;
}
Cube split(Cube u,bool side){
 for(auto &p:u.v)p<<=1;
 int n=u.v.size();
 for(int i=0;i<n;i++)u.v.push_back(u.v[i]|1);
 u.gs<<=1;u.l++;
 (side?u.side:u.vars).push_back(u.l);
 return u;
}
void dfs(const Cube&u,int skip,bool side,int d){
 if(skip>maxskip||d>=maxdepth||u.l>=60)return;
 bool zero=true,want=true,wantin=true;
 int m=u.v.size();
 for(int i=0;i<m;++i){
   int r=run(u.v[i]<<1)&1;
   int prev=side?((i&(m/4))!=0):((i&(m/2))!=0),a=side?((i&(m/2))!=0):1;
   zero&=!r;want&=r==(a&&prev);wantin&=r==(a&&!prev);
   if(!(zero||want||wantin))return;
 }
 if(zero){
   for(int j=0;j<2;j++)dfs(extend(u,j),skip+1,side,d);
   if(WITHA&&!side)dfs(split(u,true),skip+1,true,d);
 }
 if((want||wantin)&&(!WITHA||side)){
   auto w=split(u,false);++successes[d+1];
   if(successes[d+1]<10||d+1>=4)out(w,want?"pos":"neg",d+1);
   if(successes[5]>=100)exit(0);
   dfs(w,0,false,d+1);
 }
}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):12;
 period=argc>2?atoi(argv[2]):16;maxdepth=argc>3?atoi(argv[3]):6;maxskip=argc>4?atoi(argv[4]):10;WITHA=argc>5?atoi(argv[5]):0;
 for(I n=1;n<(1ull<<w);++n)if(run(n)==n&&run(n<<1)==((n<<1)|1)){
  hasupper++;
  Cube c={{n},{},{},n,64-__builtin_clzll(n)};
  dfs(split(c,false),0,false,0);
 }
 printf("p=%d high=%d success",period,hasupper);
 for(int i=1;i<=maxdepth;i++)printf(" %d",successes[i]);printf("\n");
}
