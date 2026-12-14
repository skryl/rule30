#include<bits/stdc++.h>
using namespace std;using V=uint32_t;using U=uint64_t;
int main(int argc,char**argv){
 int n=atoi(argv[1]);V M=1u<<n;vector<unsigned char>D(M,0);
 for(V i=0;i<M;i++)if(!D[i]){
  V x=i;int t=0,k=0;
  do{t++;k^=((x|x>>1)&1)|(x&1)<<1;x^=(x>>1)|(x>>2);}while(x!=i);
  int v=4*(__builtin_ctz(t)+1)+k;
  do{D[x]=v;x^=(x>>1)|(x>>2);}while(x!=i);
 }
 for(int m=2;m<=n;m++){
  U a=0,b=0,c=0,d=0,e=0;V K=1u<<m;
  for(V x=0;x<K;x++){
    a+=D[x]&1;b+=D[x]>>1&1;c+=D[x]&D[x>>1]&1;d+=!(D[x]&1)&&!(D[x>>1]&1);e+=(D[x]>>2)-1;
  }
  cout<<m<<' '<<double(a)/K<<' '<<double(b)/K<<' '<<double(c)/K<<' '<<double(d)/K<<' '<<double(e)/K/m<<endl;
 }
}
