#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=uint64_t;
constexpr U C=0xf197f;
bool allowed(U i){switch(i&15){
 case 1:case 2:case 6:case 9:case 10:case 14:return true;
 default:return false;}}
bool trigger(U i){return i%128==89 || i%256==57;}
int steps(U a,int limit){
 vector<U> x(limit/64+3);x[0]=a;
 for(int t=0;t<limit;t++){
   if(t%20==0){
    if(!allowed(x[0]))abort();
    if(trigger(x[0]))return t;
   }
   U c=(C>>(t%20))&1;
   int n=min(2+t/64,2+(limit-t)/64);
   for(int i=0;i<n;i++){
    U y=x[i];x[i]=(y<<1|c)^(y|y>>1|x[i+1]<<63); c=y>>63;
   }
 }
 return -1;
}
int main(int argc,char**argv){
 int longest=0,k=0;U total=0;
 int count=atoi(argv[1]),limit=atoi(argv[2]);
 for(int a=0;a<count;a++)if(allowed(a)){
  int t=steps(a,limit); total+=t;k++;
  if(t<0 || t>longest){
   printf("%x t=%d mean=%.2f\n",a,t,double(total)/k);fflush(stdout);
   longest=max(t,longest);
  }
 }
}
