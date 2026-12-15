#include <cstdio>
#include <vector>
#include <utility>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=unsigned;
constexpr U C=0xf197f;
bool allowed(U i){switch(i&15){
 case 1:case 2:case 6:case 9:case 10:case 14:return true;
 default:return false;}}
bool trigger(U i){return i%128==89 || i%256==57;}
int main(int argc,char**argv){
 for(int n=8;n<=atoi(argv[1]);n++){
   U m=1<<n; vector<unsigned char> S(m),T(m),V(m);
   for(U i=0;i<m;i++) V[i]=S[i]=allowed(i)&&!trigger(i);
   for(int round=1;round<1000;round++){
     for(int j=19;j>=0;j--){
       U c=C>>j&1;
       for(U i=0;i<m;i++){
        U x= ((i<<1|c)^(i|(i>>1)))&(m-1);
        T[i]=S[x] && ((i>>(n-1)) || S[x^(m>>1)]);
       }
       T.swap(S);
     }
     int count=0,diff=0;
     for(U i=0;i<m;i++){
       S[i]&=(allowed(i)&&!trigger(i));
       diff+=V[i]^S[i];count+=S[i];
     }
     if(!diff || !count){
       printf("n=%d rounds=%d safe=%d\n",n,round,count);fflush(stdout);break;
     }
     V=S;
   }
 }
}
