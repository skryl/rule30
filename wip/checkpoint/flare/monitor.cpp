#include <bits/stdc++.h>
using namespace std;
#include "mtbl.inc"
using U=unsigned long long;
using Z=__uint128_t;
struct Resp {int t,hit,loc;};
inline int closed(U a,int j){
 int d=__builtin_ctzll((a^pure[j]) | (1ull<<63));
 for(int s=0,p=-3;p<=d&&p<=49;p+=13,s++){
  int idx=p<0 ? ((a<<3)|lft[j])&511 : (a>>p)&511;
  if(cold[(j+pp[s])%11][idx])return p;
 }
 return -200;
}
inline U step(U a,U b,U d){return ((a<<1)|d) ^ (a | (((a>>1)|(b<<63))|((a>>0)&0)) );}
inline Z F(Z a,int j){return ((a<<1)|c[j])^(a|a>>1);}
Resp classify(Z seed,int limit=5000){
 U x[4096];x[0]=seed;x[1]=seed>>64;x[2]=0;
 int M=2;
 for(int t=0;t<=limit;t+=11){
  if((x[0]&15)!=8)return {t,1,0};
  int p=closed(x[0],0);
  if(p!=-200)return {t,0,p};
  for(int j=0;j<11;j++){
   U d=c[j];
   for(int k=0;k<M;k++){
    U a=x[k];
    x[k]=step(a,x[k+1],d);d=a>>63;
   }
   if(d){x[M++]=d;x[M]=0;}
   int p=closed(x[0],j+1==11?0:j+1);
   if(p!=-200)return {t+j+1,0,p};
  }
 }
 return {limit,-1,0};
}
int main(int argc,char**argv){
 int N=atoi(argv[1]),lim=atoi(argv[2]);
 for(auto g:pairs){
  if(argc>3&&g.prog!=atoi(argv[3]))continue;
  if(argc>4&&g.j!=atoi(argv[4]))continue;
  int mx=0,t=0,no=0,ok=0,unknown=0;
  for(int n=0;n<=N;n++){
   int low=n>=6?1<<(n-6):1;
   for(U v=0;v<(1ull<<n);v++){
    U m=(v<<4)|8;
    if(n>4&&(m&255)!=120&&(m&255)!=184&&(m&255)!=56&&(m&255)!=216&&(m&255)!=248)continue;
    auto make=[&](U a){return ((Z)a<<(n+4))|m;};
    Resp y=classify(make(g.b),lim);
    if(y.hit==1)continue;
    if(y.hit==-1){unknown++;continue;}
    no++;
    Resp z=classify(make(g.a),lim);
    Resp w=classify(make(g.h),lim);
    if(w.hit!=1)continue;
    int nt=31-__builtin_clzll(g.b^g.h);
    ok++;
    if(z.hit==0&&w.t>t || w.t>mx){
     cout<<g.prog<<" "<<g.j<<" "<<g.w<<" "<<n<<" "<<v<<" "<<z.hit<<" "<<z.t<<" "<<y.t<<" "<<w.t<<" "<<y.loc<<" "<<z.loc<<endl;
     if(z.hit==0)t=max(t,w.t);
     mx=max(mx,w.t);
    }
   }
  }
  cerr<<g.prog<<" j"<<g.j<<" best "<<mx<<" triple "<<t<<" stable "<<no<<" matched "<<ok<<" unknown "<<unknown<<endl;
 }
}
