#include <cstdio>
#include <vector>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=unsigned;
int main(int argc,char**argv){
U C=strtoul(argv[1],0,0),O=strtoul(argv[2],0,0),P=atoi(argv[3]);
for(int n=4;n<=atoi(argv[4]);n++){
   U m=1<<n; vector<unsigned char> S(m,1),T(m),V(m,1);
   for(int round=1;round<1000;round++){
     for(int j=P-1;j>=0;j--){
       U c=C>>j&1,e=O>>j&1;
       for(U i=0;i<m;i++){
        U x= ((i<<1|c)^(i|(i>>1)))&(m-1);
        T[i]=(c || e==(i&1)) && S[x] && ((i>>(n-1)) || S[x^(m>>1)]);
       }
       T.swap(S);
     }
     int count=0,diff=0;
     for(U i=0;i<m;i++){
       diff+=V[i]^S[i];count+=S[i];
     }
     if(!diff || !count){
       printf("n=%d rounds=%d safe=%d",n,round,count);
       if(count>0){int k=0;for(U i=0;i<m && k<10;i++)if(S[i])printf(" %x",i),k++;}
       puts("");fflush(stdout);break;
     }
     V=S;
   }
 }
}
