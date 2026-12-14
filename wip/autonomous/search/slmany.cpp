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
bool witness(int k,U p,int d,int cap,int want0,int want1){
 for(int j=0;j<=1;j++){
  sym s; s.init(0,cap);s.n=k+1;s.v[0]=p|(W(j)<<k);
  bool ok=false;
  for(int t=1;t<=d;t++){
   if(!s.cross())return false;
   if(s.n<42)continue;
   ok=true;
   for(int u=0;u<s.m;u++){
    int h=hit(s.v[u],1);
    if(h<0||(((h-t)&3)!=(j?want1:want0))){ok=false;break;}
   }
   if(ok)break;
  }
  if(!ok)return false;
 }
 return true;
}
mt19937_64 gen(1);
int main(int argc,char**argv){
 int maxd=atoi(argv[1]),reps=atoi(argv[2]);
 int nseen=0,passed=0;
 for(int k=1;k<=atoi(argv[3]);k++){
  for(U p=1;p<(1ULL<<k);p+=2){
   int m[2]={-1,-1},d=0;
   bool ok=true;
   for(int i=0;i<2*reps;i++){
    int j=i&1;
    W x=(W(i<2?0:gen()*W(gen()))<<(k+1))|(W(j)<<k)|p;
    int r=arriveA(x,maxd);
    if(r<0 || (m[j]!=-1&&(r&3)!=m[j]) || m[1-j]==(r&3)){ok=false;break;}
    m[j]=r&3;d=max(d,r>>2);
   }
   nseen++;
   if(!ok)continue;
   if(passed<20)cerr<<"possible "<<k<<" "<<p<<" "<<d<<" "<<m[0]<<" "<<m[1]<<endl;
   passed++;
   for(int cap:{1,2,3,4,5,6,7,8,9,10,11,12,14,16,18,22,24,28,32,36,40,44,48})if(witness(k,p,maxd,cap,m[0],m[1])){
    cout<<"success "<<k<<" "<<p<<" "<<d<<" "<<m[0]<<" "<<m[1]<<" "<<cap<<endl;break;
   }
  }
  cerr<<"width "<<k<<" passed "<<passed<<"/"<<nseen<<endl;
 }
}
