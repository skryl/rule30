#define main dummyMain
#include "pass.cpp"
#undef main
int main(int argc,char**argv){
 N=atoi(argv[1]);L=atoi(argv[2]);M=(1u<<N)-1;ext(strtoul(argv[3],nullptr,0));
 int loss=0,drop=0,up=0;
 for(int j=0;j<cand.size();j++){
  auto [a,y]=cand[j];
  if(__builtin_parityll(y))continue;
  C z=y;
  for(int b=1;b<L;b*=2)z^=z<<b;
  z=(z<<1)&mask;
  for(C x:{z,z^mask}){
   C v=x|a;
   int k=seen.at({x,v});
   bool upper=(a&((1ull<<L/2)-1))==a>>(L/2) && (y&((1ull<<L/2)-1))==y>>(L/2);
   bool lower=(x&((1ull<<L/2)-1))==x>>(L/2) && (v&((1ull<<L/2)-1))==v>>(L/2);
   if(!upper&&lower){
    if(loss<5)printf("Lost from %s to %s via %s\n",word(cand[j]).c_str(),word(cand[k]).c_str(),init(j).c_str());
    if(!__builtin_parityll(v))++drop;
    ++loss;
   }
   if(upper&&!lower)++up;
  }
 }
 printf("N=%d L=%d size=%d loss=%d viable=%d gain=%d\n",N,L,int(cand.size()),loss,drop,up);
}
