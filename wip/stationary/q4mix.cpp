#include "q15back.h"
#include <cstdlib>
using F=array<V,4>;
vector<Back> R;V iv[SIZE];int rankv[SIZE], lbl[SIZE],D,N,mode,phase;
long long seen=0;int counts[16],mixed=0;
bool quiet(const V&V){if(!mode)return true;for(int x:V)if((x%32)==16||(mode==2&&x%32==3))return false;return true;}
void verify(int d,int c,int q,const F&r,const Back&z){
 int ft=0;int cap=0;
 for(int i=0;i<4;i++){
  V A=r[i],T;
  for(int j=0;j<D;j++){
   int a;
   if(!step(A,T,(z.c>>j)&1,a)||a!=((z.q>>j)&1))abort();
   if(!quiet(A))return;
   cap=max(cap,(int)A.size());
  }
  int mask=0;for(int x:A)mask|=lbl[x];
  if(mask==3){mixed++;return;}
  ft|=(mask-1)<<i;
 }
 if(++counts[ft]>120)return;
 LL cmd=(LL(z.c)<<d)+c,maxq=(LL(z.q)<<d)+q;
 printf("%d %d %llu %llu %d\n",ft,d+D,(unsigned long long)cmd,(unsigned long long)maxq,cap);fflush(stdout);
}
void seek(int d,int c,int q,const F&r){
 seen++;
 int x=r[0][0],lim=rankv[x];
 for(auto &Y:r)if(lim)for(int y:Y)if(rankv[y]<lim){x=y;lim=rankv[x];if(!lim)break;}
 for(int i:iv[x]){
  auto&z=R[i];bool ok=true;
  for(auto&Y:r){
   if(z.S.size()<Y.size()||!binary_search(z.S.begin(),z.S.end(),Y[0])||!binary_search(z.S.begin(),z.S.end(),Y.back())){ok=false;break;}
  }
  if(!ok)continue;
  for(auto&Y:r)if(!all_of(Y.begin(),Y.end(),[&](int y){return binary_search(z.S.begin(),z.S.end(),y);})){ok=false;break;}
  if(ok)verify(d,c,q,r,z);
 }
 if(d==N)return;
 for(int op=0;op<2;op++){
  F y=r;V T;int p=-1;bool ok=true;
  for(auto&A:y){int a;if(!step(A,T,op,a)||(p>=0&&p!=a)||!quiet(A)){ok=false;break;}p=a;}
  if(ok)seek(d+1,c+(op<<d),q+(p<<d),y);
 }
}
int main(int argc,char**argv){
 D=atoi(argv[1]);N=atoi(argv[2]);mode=atoi(argv[3]);phase=argc>4?atoi(argv[4]):0;
 prepare();V B=K0;B.insert(B.end(),K1.begin(),K1.end());for(int x:K0)lbl[x]=1;for(int x:K1)lbl[x]=2;
 R=prevs(D,B,6);
 for(int i=0;i<R.size();i++)for(int x:R[i].S)iv[x].push_back(i);
 for(int j=0;j<SIZE;j++){rankv[j]=iv[j].size();marks[j]=0;}
 int r,t,x,d;F U;
 FILE*f=fopen("q4sink.txt","r");
 while(fscanf(f,"%d%d%d%d",&r,&t,&x,&d)==4){
  if(t!=phase)continue;
  int v=d==(1+t+4)%8;
  int base[]={125,4,14,19};U[v].push_back(x);U[v+2].push_back(((x<<7)|base[t])&MASK);
 }
 fclose(f);
 for(auto&A:U){sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());}
 seek(0,0,0,U);
 fprintf(stderr,"seen%lld mixed%d\n",seen,mixed);for(int z:counts)fprintf(stderr,"%d ",z);fprintf(stderr,"\n");
}
