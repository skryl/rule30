#include "zh.hpp"
constexpr int Max=128;
struct sym{
 W v[Max],y[2*Max];int n,m,cap;
 void init(int i,int c){cap=c;n=D[i];m=1;v[0]=H[i];}
 bool push(int k,U p){
  if(n+k>=127)return false;
  for(int j=0;j<m;j++)v[j]=v[j]<<k|p;
  n+=k;return true;
 }
 bool step(int b){
  if(!n)return false;
  W mask=(W(1)<<n)-1,top=W(1)<<(n-1);
  int num=0;
  for(int j=0;j<m;j++){
   W x=v[j];if(!b && (x&1))return false;
   W t=tick(x,b)&mask;
   y[num++]=t;
   if(!(x&top))y[num++]=t^top;
  }
  auto flatten=[&](){
   sort(y,y+num);
   m=int(unique(y,y+num)-y);
  };
  flatten();
  if(m>cap){
   for(int i=0;i<m;i++)y[i]&=top-1;
   num=m;flatten();n--;
  }
  assert(m<=cap);copy_n(y,m,v);return true;
 }
 bool cross(){
  if(!push(12,1992))return false;
  for(int t=0;t<10;t++)if(!step(0)||!step(1)||!step(1))return false;
  return true;
 }
 int full(){
  int h=tag(v[0]);if(h<0||n<D[h])return -1;
  for(int j=1;j<m;j++)if(tag(v[j])!=h)return -1;
  return h;
 }
};
int main(int argc,char**argv){
 int k,p,d,a,b,cap;string tag;
 while(cin>>tag>>k>>p>>d>>a>>b>>cap){
  int cost=0;
  string stats;
  for(int j=0;j<2;j++){
   int best=1000000,bcap=0,bd=0;
   for(int u=1;u<=min(cap+2,18);u++){
    sym s;s.init(0,u);s.n=k+1;s.v[0]=p|(W(j)<<k);
    for(int t=1;t<=9;t++){
     if(!s.cross())break;
     if(s.n<42)continue;
     bool ok=true;
     for(int v=0;v<s.m;v++){
      int h=hit(s.v[v],1);
      if(h<0||(((h-t)&3)!=(j?b:a))){ok=false;break;}
     }
     if(ok){if(t*u*u<best){best=t*u*u;bcap=u;bd=t;}break;}
    }
   }
   cost+=best;
   stats+=" "+to_string(bcap)+":"+to_string(bd);
  }
  if(cost<1000000)cout<<cost<<" "<<k<<" "<<p<<" "<<d<<" "<<a<<" "<<b<<stats<<endl;
 }
}
