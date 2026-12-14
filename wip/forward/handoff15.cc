#include <bits/stdc++.h>
using namespace std;
struct E{
 using u=unsigned long long;
 int f[2][27],y[2][27],c[27],C[5]={18,6,20,23,17};
 vector<array<int,2>> nxt;
 vector<int> end;
 int cnt=0;
 E(){
  int t[2][3]={{0,2,2},{2,0,1}};
  fill(c,c+27,-1);
  for(int i=0;i<5;i++)c[C[i]]=i;
  for(int q=0;q<27;q++)for(int x=0;x<2;x++){
   int b=x,r=0;
   for(int m=1;m<27;m*=3){int h=t[b][(q/m)%3];r+=h*m;b=h==2;}
   y[x][q]=b;f[x][q]=r;
  }
  vector<int> s={(1<<27)-1};
  unordered_map<int,int> idx={{s[0],0}};
  for(int i=0;i<s.size();i++){
   nxt.push_back({0,0});
   end.push_back(__builtin_popcount(s[i])==1?c[__builtin_ctz(s[i])]:-1);
   for(int b=0;b<2;b++){
    int t=0;
    for(int q=0;q<27;q++)if(s[i]>>q&1)t|=1<<f[b][q];
    if(!idx.count(t)){idx[t]=s.size();s.push_back(t);}
    nxt[i][b]=idx[t];
   }
  }
  cerr<<s.size()<<" subsets\n";
 }
 string show(u w,int n){string s;for(int i=0;i<n;i++)s+=char(48+(w>>i&1));return s;}
 int sync(u w,int n){int q=0;for(int i=0;i<n;i++){q=nxt[q][w&1];w>>=1;}return end[q];}
 int best=0,nums=0;
 void trial(u w){
  int lo[5],hi[5]={};u z[5]={};
  copy(C,C+5,lo);
  for(int l=0;l<64;l++){
   int x=w>>l&1;
   int good=0,aa[5];
   for(int i=0;i<5;i++){
    int a=y[x][lo[i]];
    hi[i]=nxt[hi[i]][a];
    lo[i]=f[x][lo[i]];
    z[i]|=u(a)<<l;
    aa[i]=end[hi[i]];if(aa[i]>=0)good++;
   }
   if(l<9||good<4)continue;
   for(int d=0;d<5;d++){
    int m=0,t=lo[(d+1)%5];
    u v[4];
    int g[4];
    for(int i=0;i<5;i++)if(i!=d){
     if(aa[i]<0||lo[i]!=t)break;
     v[i-(i>d)]=z[i];g[i-(i>d)]=aa[i];m|=1<<aa[i];
    }
    if(__builtin_popcount(m)!=4)continue;
    nums++;
    if(t!=6)continue;
    int n=l+1;
    u v1=(v[0]^v[1])&(v[2]^v[3]);
    u v2=(v[0]^v[2])&(v[1]^v[3]);
    u v3=(v[0]^v[3])&(v[1]^v[2]);
    u bi[3]={v1&v2,v1&v3,v2&v3};
    for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)
    for(u j=bi[a];j;j&=j-1)for(u k=bi[b];k;k&=k-1){
     u r=(j&-j)|(k&-k);int q=0;
     for(int i=0;i<4;i++){
      int pass=0;
      for(int h=0;h<4;h++)if(i!=h&&sync((v[i]&~r)|(v[h]&r),n)==g[h])pass++;
      if(pass==3)q++;
     }
     if(q>best||q==4){
      best=q;
      cout<<"score "<<q<<" "<<show(w,n)<<" skip "<<d<<" t "<<t<<" bits "<<__builtin_ctzll(j)<<" "<<__builtin_ctzll(k)<<" ";
      for(int i=0;i<4;i++)cout<<g[i]<<","<<show(v[i],n)<<" ";
      cout<<"\n"<<flush;
     }
     if(q==4)cnt++;
    }
   }
  }
 }
};
int main(int argc,char**argv){
 E h;mt19937_64 r(123);for(int i=0;i<atoi(argv[1]);i++)h.trial(r());
 cerr<<"nums "<<h.nums<<" count "<<h.cnt<<"\n";
}
