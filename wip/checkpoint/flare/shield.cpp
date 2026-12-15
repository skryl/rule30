#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=atoi(argv[1]),L=atoi(argv[2]),v=atoi(argv[3]),p=atoi(argv[4]),w=atoi(argv[5]); string s=argv[6];
 int N=1<<w,M=N-1;
 auto bit=[&](int t,int i){return s[(p+v*t+i+L)%L]-'0';};
 vector<int> q(N,1),z(N,1),old;
 for(int r=0;r<100;r++){
  old=q;
  for(int t=n-1;t>=0;t--){
   int c=bit(t,-1),a=bit(t,0);
   for(int j=0;j<N;j++){
    if(!c&&((j&1)!=a)){z[j]=0;continue;}
    int l=((j<<1|c)^(j|j>>1))&M;
    int e=l^(((~j)>>(w-1)&1)<<(w-1));
    z[j]=q[l]&&q[e];
   }
   q.swap(z);
  }
  if(old==q)break;
 }
 int cnt=count(q.begin(),q.end(),1);
 cout<<p<<" "<<w<<" "<<cnt;
 for(int j=0;j<N&&cnt;j++)if(q[j]){
  cout<<" "<<j;
  if(--cnt==0||j>256)break;
 }
 cout<<"\n";
}
