#include <vector>
#include <iostream>
#include <bit>
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
for(int p=1;p<=atoi(argv[1]);p++) {
 const unsigned N=1u<<p;
 vector<uint8_t> ok(N);
 for(unsigned w=0;w<N;w++) {
    U a=0,b=w;
    for(int j=2;j<=2*p+1;j++){U c=(a>>1)^(a|b);a=b;b=c;}
    ok[w]=!((a|b)&1);
 }
 long m=count(ok.begin(),ok.end(),1), pass=0;
 bool changed=true;
 while(changed){
    changed=false;
    for(unsigned w=0;w<N;w++) if(ok[w]){
      unsigned u=(2*w)&(N-1),v=w>>1;
      if((!ok[u]&&!ok[u|1]) ||(!ok[v]&&!ok[v|(N>>1)])) {
          ok[w]=0; m--; changed=true;
      }
    }
    pass++;
 }
 vector<unsigned> first;long branching=0;
 for(unsigned w=0;w<N;w++)if(ok[w]){
    if(first.size()<12) first.push_back(w);
    unsigned u=(2*w)&(N-1);
    if(ok[u]&&ok[u|1]) branching++;
 }
 cout<<p<<" "<<m<<" "<<branching<<" "<<pass<<": ";
 for(unsigned w:first)cout<<w<<" ";
 cout<<endl;
}
}
