#include <bits/stdc++.h>
using namespace std;
using u=__uint128_t;
using t=uint64_t;
constexpr u low=(u(1)<<82)-1;
u push(u x){return x^((x<<1)|(x<<2));}
u advance(u x){
 u y=x;
 for(int i=0;i<6;i++)y=push(y);
 return (x>>70)|(y&(low^4095));
}
u prep(u x){u a=push(x);return push(push(a)^1^(a&1?0:2));}
u seed(u w){
 u e=630571666023UL;
 u v=w|((prep(e)&((u(1)<<40)-1))<<30);
 return (v|(prep(e|((push(push(push(v)))^1)<<40))<<30))&low;
}
void show(u z){cout<<hex<<(t)(z>>64)<<setw(16)<<setfill('0')<<(t)z<<dec;}
int main(int argc,char**argv){
 string w=argv[1];u bits=0;for(int i=0;i<w.size();i++)bits|=u(w[i]=='1')<<i;
 u z=seed(bits);
 show(z);cout<<"\n"<<flush;
 u slow=z,fast=advance(z);
 t i=1,lambda=1,power=1;
 while(slow!=fast){
  if(power==lambda){slow=fast;power*=2;lambda=0;}
  fast=advance(fast);i++;lambda++;
  if(!(i&((1ULL<<29)-1)))cerr<<"steps "<<i<<"\n";
  if(i>=(1ULL<<37))return 0;
 }
 cout<<"found cycle after "<<i<<" steps, chunks "<<lambda<<" length "<<70*lambda<<"\n"<<flush;
 t onset=0;
 slow=z;fast=z;for(t j=0;j<lambda;j++)fast=advance(fast);
 while(slow!=fast){onset++;slow=advance(slow);fast=advance(fast);}
 cout<<"onset "<<70*onset<<" rays ";show(fast);cout<<"\n"<<flush;
}
