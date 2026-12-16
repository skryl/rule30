#include "pitchmatch.h"
using Lint=long long;
struct Trace {U q[8],dest[5];int n;};
struct T {G x;int w;};
inline T tick(T a,int k){
 int d[16]={};d[0]=a.w;
 for(int j=0;j<k;j++){
  d[j+1]=max(d[j+1],d[j]-2);
  if(j<=k-3&&d[j]>=6)d[j+3]=max(d[j+3],d[j]-loss3[(a.x>>(d[j]-6))&63]);
  a.x^=(a.x>>1)|(a.x>>2);
 }
 return {a.x,d[k]};
}
Trace g;
T rows[5][8];
int pop[13][64][2]={};
void check(int drop){
 int n=g.n;
 for(int j=0;j<5;j++){
  if(j==drop)continue;
  T v={(q5[j]<<12)+1097,20};
  for(int i=0;i<n;i++){
   v={(v.x<<19)|g.q[i],v.w+19};
   rows[j][i]=v;
   v=tick(v,13);v.w=min(v.w,28);
   v.x&=(1ULL<<v.w)-1;
  }
  if(v.w<20||(v.x&Mask)!=((q5[g.dest[j]]<<12)+1097))return;
 }
 for(int i=0;i<n;i++){
  for(int d=0;d<13;d++){
   T current[5];int w=42;
   for(int j=0;j<5;j++)if(j!=drop){
    current[j]=tick(rows[j][i],d);w=min(w,current[j].w);
   }
   for(int s=26-2*d;s<w;s++){
    int mask=0;
    for(int j=0;j<5;j++)if(j!=drop && (current[j].x>>s&1))mask|=1<<j;
    if(__builtin_popcount(mask)!=2)continue;
    int perm[5]={};int ok=1;
    for(int j=0;j<5;j++)if(j!=drop){
      T v=current[j];v.x^=1ULL<<s;
      v=tick(v,13-d);
      for(int h=i+1;h<n;h++){
       v.w=min(v.w,28);v.x&=(1ULL<<v.w)-1;
       v=tick({(v.x<<19)|g.q[h],v.w+19},13);
      }
      int to=5;
      for(int k=0;k<5;k++)if(k!=drop&&v.w>=20&&(v.x&Mask)==((q5[g.dest[k]]<<12)+1097))to=k;
      if(to==5||((mask>>j^mask>>to)&1)==0){ok=0;break;}
      perm[j]=to;
    }
    if(!ok)continue;
    for(int j=0;j<5;j++)if(j!=drop && perm[perm[j]]!=j)ok=0;
    if(!ok)continue;
    int offset=s+d-30;
    int later=0,laterflip=0;
    if(i*13+d+8<=n*13){
      for(int j=0;j<5;j++)if(j!=drop){
       for(int change=0;change<2;change++){
        T v=current[j]; v.x^=G(change)<<s;int h=s-8;
        if(d<=5)v=tick(v,8);
        else{
         v=tick(v,13-d);
         v=tick({(v.x<<19)|g.q[i+1],v.w+19},d-5);h+=19;
        }
        if(h>=v.w||h<0){later|=32;laterflip|=32;continue;}
        if((v.x>>h)&1)(change?laterflip:later)|=1<<j;
       }
      }
    }
    pop[d][offset+25][0]++;
    if(later==mask&&((laterflip^mask)|(1<<drop))==31&&(laterflip&mask)==0)pop[d][offset+25][1]++;
    cout<<d<<" "<<offset<<" "<<i<<" "<<mask<<" "<<drop<<" "<<later<<" "<<laterflip<<" ";
    for(int j=0;j<5;j++)cout<<perm[j];cout<<" ";for(int j=0;j<5;j++)cout<<g.dest[j];cout<<" |";
    for(int h=0;h<n;h++)cout<<" "<<g.q[h];cout<<"\n";
   }
  }
 }
}
int main(){
 setup();
 ifstream in("pitchmaps0.out");
 string line;
 while(getline(in,line)){
   istringstream s(line);int k,c,d;string z;
   s>>k>>c>>g.q[0]>>g.q[1]>>z>>d;
   if(!s||d<4)continue;
   g.n=k+2;for(int i=2;i<g.n;i++)g.q[i]=153202;
   for(int j=0;j<5;j++)g.dest[j]=z[j]-48;
   for(int j=0;j<5;j++){
     int seen=0;for(int l=0;l<5;l++)if(j!=l && g.dest[l]<5)seen|=1<<g.dest[l];
     if(__builtin_popcount(seen)==4)check(j);
   }
 }
 for(int d=0;d<13;d++)for(int k=0;k<64;k++)if(pop[d][k][0]){
  int x=k-25;
  int d2=(d+8)%13;int x2=d>=5?x+6:x;
  if(x2+25<64 && pop[d2][x2+25][0])cerr<<d<<" "<<x<<": "<<pop[d][k][0]<<" "<<pop[d][k][1]<<" -> "<<d2<<" "<<x2<<" : "<<pop[d2][x2+25][0]<<endl;
 }
}
