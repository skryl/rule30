#include <bits/stdc++.h>
using namespace std;
using u=__uint128_t;
using t=uint64_t;
u push(u x){return x^((x<<1)|(x<<2));}
void show(u z){cout<<hex<<(t)(z>>64)<<setw(16)<<setfill('0')<<(t)z<<dec;}
int main(int argc,char**argv){
 u x=0;
 for(char a:string(argv[1]))x=(x<<4)|(a<='9'?a-'0':a-'a'+10);
 int n=atoi(argv[2]);
 u mask=(u(1)<<n)-1;
 x&=mask;
 u y=x;show(x);cout<<"\n";
 t ticks=1;
 for(int i=1;i<=atoi(argv[3]);i++){
  t p=t(1)<<i;
  for(;ticks<=p;ticks++) y=push(y);
  int w=0;u d=(x^y)&mask;while(!(d>>w&1)&&w<n)w++;
  cout<<i<<" "<<w<<"\n"<<flush;
  if(w==n){
   u z=x;for(t j=0;j<p-6;j++)z=push(z);
   z&=mask;show(z);cout<<" "<<int((z>>82)&1)<<" "<<int((z>>102)&1)<<"\n"<<flush;
   return 0;
  }
 }
}
