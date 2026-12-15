#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
using B=uint32_t;
int N;
B M;
B G(B x){return x^((x>>1)|(x>>2)|((x&1)<<(N-1))|((x&3)<<(N-2)));}
B O(B x){return x&1?2:(x>>1&1);}
bool eq(B x,B y){B a=x,b=y;do{
  if(O(a)!=O(b))return false;
  a=G(a);b=G(b);
}while(a!=x ||b!=y);
return true;}
int main(){
for(N=2;N<=27;N++){
 M=(1u<<N)-1;
 std::vector<B> path;
 std::vector<unsigned char> seen(M+1);
 std::vector<std::pair<uint64_t,B>> stream;
 for(B x=0;x<=M;++x)if(!seen[x]){
   path.clear();B z=x;
   while(!seen[z]){seen[z]=1;path.push_back(z);z=G(z);}
   if(seen[z]==1){
    B a=z;
    do{
      uint64_t s=0; B b=a;
      for(int i=0;i<32;i++,b=G(b))s=(s<<2)|O(b);
      stream.push_back({s,a});a=G(a);
    }while(a!=z);
   }
   for(B y:path)seen[y]=2;
 }
 std::sort(stream.begin(),stream.end());
 int k=0;
 for(int i=0;i<stream.size();i++)for(int j=i+1;j<stream.size()&&stream[i].first==stream[j].first;j++){
   B x=stream[i].second,y=stream[j].second;
   if(eq(x,y)){
      printf("pair N=%d x=%x y=%x\n",N,x,y);
      ++k;
   }
 }
 printf("N=%d cyclic=%d equal=%d\n",N,int(stream.size()),k);fflush(stdout);
}
}
