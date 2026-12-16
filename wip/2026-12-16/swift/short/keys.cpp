#include "../eye/seed.h"
int main(){
 init();int pass=0;
 for(int q=0;q<524288;q++)if(safe(q,19)){
  V z[5]; for(int j=0;j<5;j++)z[j]=five[j];
  for(int i=1;i<=35;i++){
   int mask=0,w[5]; for(int j=0;j<5;j++){z[j].n=min(z[j].n,39); z[j]=go(z[j],i==1?q:140453,19);w[j]=id(z[j],false); if(w[j]!=-1)mask|=1<<w[j];}
   if(__builtin_popcount(mask)>=4) {
    cout<<q<<" "<<i;
    for(int s:w)cout<<" "<<s;
    cout<<"\n";pass++;break;
   }
  }
 }
 cerr<<pass<<" ok\n";
}
