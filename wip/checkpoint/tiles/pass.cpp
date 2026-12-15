#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdint>
#include <set>
#include <unordered_map>
using B=uint32_t;
using C=uint64_t;
using V=std::pair<C,C>;
int N,L;B M;
B O(B x){return (x&1)?2:(x&2)?1:0;}
B T(B x,C u){return x^((x>>1)|(x>>2)|((u&1)<<(N-1))|((u&2)<<(N-3)));}
B G(B x){return T(x,(x&1)?3:((x&2)?1:0));}
struct H{size_t operator()(V z)const{return z.first*6364136223846793005ULL^z.second;}};
std::vector<V> cand;
std::unordered_map<V,int,H> seen;
std::vector<int> pred;
C mask;
void insert(V x,int p){
 auto it=seen.emplace(x,cand.size());
 if(it.second){cand.push_back(x);pred.push_back(p);}
}
void ext(B a){
 C A=0,Y=0;
 for(int i=0;i<L;i++){
   A|=C(a&1)<<i;
   Y|=C((a&3)!=0)<<i;
   a=G(a);
 }
 mask=(1ull<<L)-1;
 seen.clear();cand.clear();pred.clear();
 insert({A,Y},-1);
 for(int k=0;k<cand.size();k++){
   auto [b,c]=cand[k];
   if(__builtin_parityll(c))continue;
   C z=c;
   for(int i=1;i<L;i*=2)z^=z<<i;
   z=(z<<1)&mask;
   insert({z,z|b},k);
   z^=mask;
   insert({z,z|b},k);
 }
}
std::string word(V z){
 std::string s;
 for(int i=0;i<L;i++)s+=char('0'+(z.first>>i&1)+(z.second>>i&1));
 return s;
}
std::string init(int k){
 std::string s;
 while(k>0){
   s+=char('0'+(cand[k].first&1));
   k=pred[k];
 }
 return s;
}
void go(B a,B b){
 auto [A,Y]=cand[0];
 int n=0;
 for(int i=0;i<cand.size();i++){
    auto [f,g]=cand[i];
    B x=a,y=b;
    C q=0,r=0;
    for(int j=0;j<L;j++){
       q|=((x&1)^(A>>j&1))|(((x&3)!=0)^(Y>>j&1));
       if(q)break;
       r|=((y&1)^(A>>j&1))|(((y&3)!=0)^(Y>>j&1));
       C u=((f>>j&1)<<1)|(g>>j&1);
       x=T(x,u);y=T(y,u);
    }
    if(q||(x!=a&&x!=b))continue;
    const char *type=(x==b?y==a&&!r?"write":"set":"test");
    if(i==0)continue;
    printf("%s %d %d %x %x %x %x %llu %s %s %s\n",type,N,L,a,b,x,y,(long long)r,word(cand[0]).c_str(),word(cand[i]).c_str(),init(i).c_str());
    n++;
 }
}
int main(){
 int n; unsigned x,y;
 while(scanf("pair N=%d x=%x y=%x\n",&n,&x,&y)==3){
  N=n;M=(1u<<N)-1;L=17;
  ext(x);
  go(x,y);go(y,x);
 }
}
