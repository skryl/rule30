#include <map>
#define main dummyMain
#include "pass.cpp"
#undef main
bool carries(B a,B b,V idle,V first){
 B x=a;
 auto [A,Y]=idle;
 auto [f,g]=first;
 for(int j=0;j<17;j++){
  if(((x&1)^(A>>j&1))||(((x&3)!=0)^(Y>>j&1)))return false;
  C u=((f>>j&1)<<1)|(g>>j&1);
  x=T(x,u);
 }
 return x==b;
}
int main(){
 int n;B a,b;
 bool first=true;
 std::map<V,std::vector<int>> patterns;
 while(scanf("pair N=%d x=%x y=%x\n",&n,&a,&b)==3){
  N=n;M=(1u<<N)-1;L=34;
  if(first){
   first=false;ext(a);
   for(int j=0;j<cand.size();j++){
    auto [f,g]=cand[j];
    patterns[{f&131071,g&131071}].push_back(j);
   }
   fprintf(stderr,"streams %d, first halves %d\n",(int)cand.size(),(int)patterns.size());
  }
  C A=0,Y=0;
  B z=a;
  for(int i=0;i<L;i++){
   A|=C(z&1)<<i;Y|=C((z&3)!=0)<<i;z=G(z);
  }
  V U={A,Y};
  if(!seen.count(U)){fprintf(stderr,"missing %x\n",a);continue;}
  int nh=0,kk=0;
  for(const auto &[p,v]:patterns)if(carries(a,b,U,p)){
    ++nh;
    for(int j:v){
      auto [f,g]=cand[j];
      if(carries(b,a,U,{f>>17,g>>17})){
       printf("switch %x %x %s %s %s\n",a,b,word(U).c_str(),word(cand[j]).c_str(),init(j).c_str());fflush(stdout);++kk;
      }
    }
  }
  fprintf(stderr,"a=%x b=%x carries=%d switches=%d\n",a,b,nh,kk);
 }
}
