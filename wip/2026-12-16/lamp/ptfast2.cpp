#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;
using U=uint64_t;
using V=__m512i;
inline U evo(U x,int n){while(n--)x^=(x>>1)|(x>>2);return x;}
vector<int> safe(){
 vector<int>a;
 for(int x=0;x<1<<19;x++){
  bool ok=true;
  for(int i=0;i<2&&ok;i++)for(int j=1;j<128;j++)if(((evo((x<<1)|i,10)^evo((x<<1)|i|(j<<20),10))&127)){ok=false;break;}
  if(ok)a.push_back(x);
 }
 return a;
}
inline V sr(V a,V b,int n){
 if(n==1)return _mm512_shrdi_epi64(a,b,1);
 return _mm512_shrdi_epi64(a,b,2);
}
inline V hop(V a,V b){return _mm512_ternarylogic_epi64(a,sr(a,b,1),sr(a,b,2),0x1e);}
inline V spl(U a){return _mm512_set1_epi64(a);}
inline V prep(V a,V b){return _mm512_shldi_epi64(a,b,19);}

inline V ev(V x,int n=13){while(n--)x=hop(x,spl(0));return x;}
inline V add(V x,int q){return _mm512_slli_epi64(x,19)|spl(q);}
inline int inv(int n,U dest,U word){
 U q=word&~U((1<<n)-1);
 for(int j=n-1;j>=0;j--)q^=(evo(q,13)^dest)&(1u<<j);
 return q&524287;
}
mt19937_64 rng;
unsigned char safeQ[1<<19],lossT[64];
vector<int>stock;
int width(U z,int n,int t=13){
 int b[16]={};b[0]=n;
 for(int i=0;i<t;i++){
  int m=b[i];if(m<2)return 0;
  b[i+1]=max(b[i+1],m-2);
  if(m>=6&&i+3<=t)b[i+3]=max(b[i+3],m-int(lossT[(z>>(m-6))&63]));
  z=evo(z,1);
 }
 return b[t];
}


const int M=16384;
struct Pair{int i,x;};
unsigned short inverseTable[2][65536];
int heads[2][512],cnts[2][512],mate[2*M],args[2][2*M],idx[2*M];
alignas(64) U codeval[2*M],p[2*M],s[2*M],u[2*M],y[2*M];
int main(int argc,char**argv){
 FILE*f=fopen("safe19.bin","rb");int v;
 while(fread(&v,4,1,f)){safeQ[v]=1;stock.push_back(v);}
 fclose(f);
 f=fopen("loss.bin","rb");if(fread(lossT,1,64,f)!=64)return 1;fclose(f);
 int j=atoi(argv[1]),runs=atoi(argv[2]);rng.seed(atoi(argv[3]));
 int n=j+9,mask=(1<<n)-1,site=j+11,lo=1<<j;
 int P[]={78,238,26,50,178};
 int A=atoi(argv[4]),B=atoi(argv[5]);
 int start[]={P[A]<<(j+1),P[B]<<(j+1)};
 int target[]={P[(A+3)%5]<<(j+1),P[(B+3)%5]<<(j+1)};
 int same=argc>=7?atoi(argv[6]):0,cap=argc>=8?atoi(argv[7]):1000;
 int bits=19-j,groups=1<<bits;
 vector<int>safeLow[512];
 for(int x:stock)safeLow[x>>j].push_back(x);
 int cnt[10]={}, size=0;
 for(int i=0;i<2*lo;i++)p[i]=start[i/lo]+(i%lo);
 auto checked=[&](int idx,int q1,int q2,int q3){
  U a=p[idx]<<19|q1;
  int h=min(45,width(a,n+19));a=evo(a,13)<<19|q2;
  h=min(45,width(a,h+19));a=evo(a,13)<<19|q3;
  return width(a,h+19)>=n;
 };
 Pair options[2][M];
 for(int it=0;it<runs;it++){
  int q=stock[rng()%stock.size()],r=stock[rng()%stock.size()];
  memset(cnts,0,sizeof cnts);
  memset(heads,0xff,sizeof heads);
  for(int i=0;i<2*lo;i+=8){
   V k=ev(add(_mm512_load_si512(p+i),q),8);
   V l=ev(add(ev(k,5),r));
   _mm512_store_si512(s+i,k);
   _mm512_store_si512(u+i,l);
   V h=_mm512_slli_epi64(_mm512_srlv_epi64(l,spl(j-10)),9);
   V targetvec=spl(target[i/lo]>>j);
   for(int d=8;d>=0;d--)h^=(ev(h)^targetvec)&spl(1<<d);
   _mm512_store_si512(codeval+i,h & spl(511));
  }
  for(int g=0;g<2;g++){
   int high=g==0?A==4:B==4;
   for(int i=g*lo;i<(g+1)*lo;i++){
    bool ok=(s[i]>>site&1)==high;
    int z=codeval[i];
    if((z>>bits)!=(u[i]&((1<<(j-10))-1)))ok=false;
    int b=z&(groups-1);
    if(same){
     idx[i]=ok?b:-1;
     if(!g||!ok||idx[i-lo]!=b)continue;
     int t=i-lo;
     mate[t]=heads[0][b];heads[0][b]=t;cnts[0][b]++;
    }
    if(!ok)continue;
    mate[i]=heads[g][b];heads[g][b]=i;cnts[g][b]++;
   }
  }
  for(int b=0;b<groups;b++){
   if(cnts[0][b]<2||cnts[1][b]<2||safeLow[b].empty())continue;
   cnt[0]++;
   int t=safeLow[b][rng()%safeLow[b].size()];
   int nw[2]={};
   for(int g=0;g<2;g++){
    for(int i=heads[g][b];i>=0;i=mate[i]){
     int out=evo(u[i]<<19|t,13)&mask;
     if((out>>j)!=(target[g]>>j))abort();options[g][nw[g]++]={i,out};
    }
   }
   auto good=[&](int g){for(int k=1;k<nw[g];k++)if(options[g][k].x!=options[g][0].x)return true;return false;};
   if(!good(0))continue;
   cnt[1]++;
   if(!good(1))continue;
   cnt[2]++;
   for(int g=0;g<2;g++){
    int k=0;
    for(int h=0;h<nw[g];h++){
     int i=options[g][h].i;
     if(checked(i,q,r,t))options[g][k++]=options[g][h];
    }
    nw[g]=k;
   }
   if(!good(0)||!good(1))continue;
   cnt[3]++;
   if(same){
    if(nw[0]!=nw[1])continue;
    bool flag=true;
    for(int i=0;i<nw[0];i++)if((options[0][i].i%lo)!=(options[1][i].i%lo)){flag=false;break;}
    if(!flag)continue;
   }
   cnt[4]++;
   cout<<j<<" "<<A<<" "<<B<<" "<<q<<" "<<r<<" "<<t;
   for(int g=0;g<2;g++){
    cout<<" "<<nw[g];
    for(int h=0;h<nw[g];h++)cout<<" "<<p[options[g][h].i]<<" "<<options[g][h].x;
   }
   cout<<endl;
   if(++size>=cap)goto end;
  }
 }
 end:
 cerr<<j<<" "<<A<<" "<<B<<" ";
 for(int k=0;k<5;k++)cerr<<cnt[k]<<" ";
 cerr<<endl;
}

