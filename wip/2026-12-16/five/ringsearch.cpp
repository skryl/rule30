#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <numeric>
#include <random>
#include <set>
using namespace std;
int main(){
 mt19937_64 gen(0x509a296);
 for(unsigned n=28;n<=47;n++){
   uint64_t mask=(1ull<<n)-1;
   auto rot=[&](uint64_t x, int k){k%=n;return ((x>>k)|(x<<(n-k)))&mask;};
   auto st=[&](uint64_t x){return (((x<<1)|(x>>(n-1)))^(x|((x>>1)|(x<<(n-1)))))&mask;};
   set<unsigned> seen;
   for(unsigned trial=0;trial<40;trial++){
      uint64_t y=gen()&mask,x=y;unsigned k=1,p=0;
      do {if(k==p){x=y;k*=2;p=0;} y=st(y);p++;} while(x!=y&&k<4000000);
      if(x!=y||!seen.insert(p).second) continue;
      int d=1;while(rot(x,d)!=x)d++; if(d!=n)continue;
      int mn=p;
      for(int i=n;i>=2;i--)if(p%i==0){
         uint64_t q=x;for(int j=0;j<p/i;j++)q=st(q);
         int r=1;while(r<n&&rot(x,r)!=q)r++;
         if (r<n){mn=p/i;break;}
      }
      printf("%u %llu %u r %u %u\n",n,(unsigned long long)x,p,n,mn);
      fflush(stdout);
   }
 }
}
