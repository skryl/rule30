#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=uint64_t;
int steps(U a,int limit){
 vector<U> x(limit/64+5);x[0]=a;
 for(int t=0;t<limit;t++){
   if(t%5==0 && ((t/5%2)==(x[0]&1)))return t;
   U c=t%5!=0;
   int n=min(3+t/64,3+(limit-t)/64);
   for(int i=0;i<n;i++){
    U y=x[i];x[i]=(y<<1|c)^(y|y>>1|x[i+1]<<63); c=y>>63;
   }
 }
 return -1;
}
int main(int argc,char**argv){
 int longest=0,k=0;U total=0;
 int count=atoi(argv[1]),limit=atoi(argv[2]);
 for(int a=1;a<count;a+=2){
  int t=steps(a,limit); total+=t;k++;
  if(t<0 || t>longest){
   printf("%x t=%d mean=%.2f\n",a,t,double(total)/k);fflush(stdout);
   longest=max(t,longest);
  }
 }
}
