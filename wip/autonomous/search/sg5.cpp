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
W num(string p){W x=0;for(char c:p)x=x*16+(c<='9'?c-'0':c-'a'+10);return x;}
int L[6]={74,70,74,68,60,70};
W J[6]={num("2fb2efa90fc80073757"),num("3f911050fc80073757"),num("2fb2efad0fc80073757"),num("9621050fc80073757"),num("b4890fc80073757"),num("123cd490fc80073757")};
bool B[6]={0,1,1,1,0,0};
int mask(sym& s,int b){
 int m=0;
 for(int i=0;i<s.m;i++){
  bool ok=false;
  for(int j=0;j<6;j++)if(B[j]==b && s.n>=L[j] && s.v[i]%(W(1)<<L[j])==J[j]){
   m |= 1<<j;ok=true;break;
  }
  if(!ok)return 0;
 }
 return m;
}
int main(int argc,char**argv){
 int n,k,p,z,t,bit;U code;
 int maxcap=atoi(argv[1]),maxd=atoi(argv[2]);int best=INT_MAX;
 while(cin>>t>>n>>code>>k>>p>>z>>bit){
  int r[2][32]={},M[2][32]={};
  for(int q=0;q<2;q++){
   for(int cap=3;cap<=maxcap;cap++){
    sym s;s.init(0,cap);s.n=42;s.v[0]=F[1][3-2*q];bool ok=true;
    for(int l=0;l<t;l++)if(!s.cross()){ok=false;break;}
    for(int l=0;ok&&l<n;l++)if(!s.step(code>>l&1))ok=false;
    if(!ok||!s.push(k,p))continue;
    for(int j=1;j<=maxd;j++){
     if(!s.cross())break;
     if(j%4!=z%4 || r[q][j])continue;
     int m=mask(s,0);
     if(m){r[q][j]=cap;M[q][j]=m;}
    }
    if(q==1){
     bool done=false;for(int j=1;j<=maxd;j++)if(r[0][j]&&r[1][j]&&!(M[0][j]&M[1][j]))done=true;
     if(done)break;
    }
   }
   if(q==0 && !*max_element(r[0],r[0]+32))break;
  }
  for(int j=1;j<=maxd;j++)if(r[0][j]&&r[1][j]&&!(M[0][j]&M[1][j])){
   int cost=(r[0][j]*r[0][j]+r[1][j]*r[1][j])*(30*(j+t)+n);
   cout<<cost<<" "<<t<<" "<<n<<" "<<code<<" "<<k<<" "<<p<<" "<<j<<" "<<bit;
   for(int q=0;q<2;q++)cout<<" "<<r[q][j]<<":"<<M[q][j];
   cout<<endl;
   best=min(best,cost);
  }
 }
}
