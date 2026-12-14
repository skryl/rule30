#include "macro.h"
#include "basin.h"
#include "sink15.h"
#include <bitset>
#include <unordered_set>
using namespace std;
V rev[3][SIZE];
struct Back{
 int c=0,q=0;V S;
};
using LL=uint64_t;
LL hashS(const V &S){LL h=0x113f80000004abc1ULL;for(int x:S)h=(h^x)*0x100000001b3ULL;return h;}
void prepare(){
 for(int x=0;x<SIZE;x++)for(int op=0;op<2;op++){
  int key=op?2:(x&1);
  rev[key][tick(x,op)].push_back(x);
 }
}
vector<Back> prevs(int depth,V source,int minsize=1){
 sort(source.begin(),source.end());
 vector<Back> A={{0,0,source}},B;int gen=0;
 unordered_set<LL> used;
 for(int j=0;j<depth;j++){
  used.clear();long long total=0;
  for(auto&r:A){
   gen++;
   for(int x:r.S)marks[x]=gen;
   for(int op=0;op<3;op++){
    Back b{2*r.c+(op==2),2*r.q+(op==1),{}};
    for(int y:r.S)for(int x:rev[op][y])if((x&TOP)||marks[y^TOP]==gen)b.S.push_back(x);
    if((int)b.S.size()<minsize)continue;
    sort(b.S.begin(),b.S.end());
    if(used.insert(hashS(b.S)).second){total+=b.S.size();B.push_back(move(b));}
   }
  }
  fprintf(stderr,"rev j=%d n=%lu total=%lld\n",j+1,B.size(),total);
  A.swap(B);B.clear();
  if(total>50000000||A.size()>100000)break;
 }
 return A;
}
