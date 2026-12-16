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

const int M=1024;
struct Pair{int i,x;};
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
 int ea=argc>=7?atoi(argv[6]):8;
 int cnt[10]={}, size=0, ways=0;
 alignas(64) U p[2*M],s[2*M],u[2*M],y[2*M],w[2*M];
 for(int i=0;i<2*lo;i++)p[i]=start[i/lo]+(i%lo);
 auto checked=[&](int idx,int q1,int q2,int q3){
  U a=p[idx]<<19|q1;
  int h=min(45,width(a,n+19));a=evo(a,13)<<19|q2;
  h=min(45,width(a,h+19));a=evo(a,13)<<19|q3;
  return width(a,h+19)>=n;
 };
 for(int it=0;it<runs;it++){
  int q=stock[rng()%stock.size()],r=stock[rng()%stock.size()];
  int count[2]={},idx[2][M];
  for(int i=0;i<2*lo;i+=8){
   V k=ev(add(_mm512_load_si512(p+i),q),8);
   V l=ev(add(ev(k,5),r));
   _mm512_store_si512(s+i,k);
   _mm512_store_si512(u+i,l);
  }
  for(int i=0;i<2*lo;i++){
   int g=i/lo;
   if((s[i]>>site&1)!=(g==0?(A==4):(B==4)))continue;
   idx[g][count[g]++]=i;
  }
  if(min(count[0],count[1])<2)continue;
  cnt[0]++;
  for(int m=0;m<ea;m++){
   int a=idx[0][rng()%count[0]];
   int dst=target[0]|(rng()%lo);
   int t=inv(n,dst,(u[a]<<19)|(rng()&524287));
   if(!safeQ[t])continue;
   cnt[1]++;
   for(int i=0;i<2*lo;i+=8)_mm512_store_si512(y+i,ev(add(_mm512_load_si512(u+i),t)));
   int nw[2]={};Pair options[2][M];
   for(int g=0;g<2;g++){
    for(int k=0;k<count[g];k++){
     int i=idx[g][k];
     int out=y[i]&mask;
     if((out>>j)!=(target[g]>>j))continue;
     options[g][nw[g]++]={i,out};
    }
   }
   if(nw[0]<2)continue;
   cnt[2]++;
   auto good=[&](int g){for(int k=1;k<nw[g];k++)if(options[g][k].x!=options[g][0].x)return true;return false;};
   if(!good(0))continue;
   cnt[3]++;
   if(!nw[1])continue;
   cnt[4]++;
   if(!good(1))continue;
   cnt[5]++;
   for(int g=0;g<2;g++){
    int k=0;
    for(int h=0;h<nw[g];h++){
     int i=options[g][h].i;
     if(checked(i,q,r,t))options[g][k++]=options[g][h];
    }
    nw[g]=k;
   }
   if(!good(0)||!good(1))continue;
   cnt[6]++;
   cout<<j<<" "<<A<<" "<<B<<" "<<q<<" "<<r<<" "<<t;
   for(int g=0;g<2;g++){
    cout<<" "<<nw[g];
    for(int h=0;h<nw[g];h++)cout<<" "<<p[options[g][h].i]<<" "<<options[g][h].x;
   }
   cout<<endl;
   if(++size>=100)goto end;
  }
 }
 end:
 cerr<<j<<" "<<A<<" "<<B<<" ";
 for(int k=0;k<7;k++)cerr<<cnt[k]<<" ";
 cerr<<endl;
}

