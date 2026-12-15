#include <cstdint>
#include <cstdio>
using B=uint64_t;
B rot(B x,int n){return x^((x>>1)|(x>>2)|((x&1)<<(n-1))|((x&3)<<(n-2)));}
B hop(B x){return x^((x>>1)|(x>>2));}
typedef unsigned __int128 Wide;
int n,arr[513],maxK;
int cyclic,passed,candidates,every;
void verify(B y){
  ++every;
  B w=y;
  for(int k=1;k<=maxK;k++){
    w=rot(w,n);
    if (w==y) {
      ++cyclic;
      B z=y|y<<n;
      B q=z^1;
      for(int j=1;j<=maxK;j++) {
        q=rot(q,n*2);
        if (j%k==0 && (q^z)==(1ull|(1ull<<n))) {
          ++passed;
          Wide mask=(((Wide)1)<<(2*n))-1, wx=mask/((1ull<<n)-1)*y;
          Wide zz=wx|((Wide)y<<(2*n)), zz1=zz^((Wide)1<<(2*n));
          for(int a=0;a<j;a++){
            zz=zz^((zz>>1)|(zz>>2));
            zz1=zz1^((zz1>>1)|(zz1>>2));
          }
          if(j<=n && (zz^zz1)==(((Wide)1<<(2*n))|((Wide)1<<n))){
            ++candidates;
            printf("Candidate N=%d y=%llx k=%d\n",n,(long long)y,j); fflush(stdout);
          }
        }
      }
      break;
    }
  }
}
void dfs(int p,B y) {
  if(p==n){verify(y);return;}
  dfs(p+1,y);
  if (p+3<=n) {dfs(p+3,y|(6ull<<p));dfs(p+3,y|(7ull<<p));}
}
int main(){
 for(n=3;n<=32;n++){
  maxK=n; cyclic=passed=candidates=every=0;
  dfs(3,6);dfs(3,7);
  printf("%d words %d cyclic %d two %d candidates %d\n",n,every,cyclic,passed,candidates);fflush(stdout);
 }
}
