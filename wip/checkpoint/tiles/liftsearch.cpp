#define main dummyMain
#include "pass.cpp"
#undef main
bool low(V a){
  C p=(1ull<<(L/2))-1;
  return (a.first&p)==a.first>>(L/2)&&(a.second&p)==a.second>>(L/2);
}
bool explore(std::string u){
 L=2*u.size();
 mask=(1ull<<L)-1;
 seen.clear();cand.clear();pred.clear();
 C A=0,Y=0;
 for(int j=0;j<L;j++){
   A|=C(u[j%(L/2)]=='2')<<j;Y|=C(u[j%(L/2)]!='0')<<j;
 }
 insert({A,Y},-1);
 for(int k=0;k<cand.size();k++){
   if(cand.size()>2000000)return false;
   auto [b,c]=cand[k];
   C z=c;
   for(int i=1;i<L;i*=2)z^=z<<i;
   z=(z<<1)&mask;
   if(!__builtin_parityll(z|b))insert({z,z|b},k);
   z^=mask;
   if(!__builtin_parityll(z|b))insert({z,z|b},k);
 }
 return true;
}
void search(std::string u){
 bool all=explore(u);
 int edges=0,closed=0,found=0;
 std::vector<std::vector<int>> back(cand.size());
 std::vector<int> Q;std::vector<bool> mark(cand.size());
 std::vector<std::pair<int,int>> loss;
 for(int i=0;i<cand.size();i++){
  auto [a,y]=cand[i];
  C z=y;
  for(int b=1;b<L;b*=2)z^=z<<b;
  z=(z<<1)&mask;
  for(C x:{z,z^mask}){
   C v=x|a;
   auto it=seen.find({x,v});if(it==seen.end())continue;
   int k=it->second;
   back[k].push_back(i);
   if(!low(cand[i])&&low(cand[k]))loss.push_back({i,k});
  }
 }
 Q.push_back(0);mark[0]=true;
 for(int j=0;j<Q.size();j++)for(int z:back[Q[j]])if(!mark[z]){mark[z]=true;Q.push_back(z);}
 for(auto [i,k]:loss)if(mark[k])++found;
 printf("%s %d known=%d complete=%d recurrent=%d lost=%d closed=%d\n",u.c_str(),L,(int)cand.size(),(int)all,int(Q.size()),int(loss.size()),found);fflush(stdout);
}
int main(){
 char s[40];
 while(scanf("%s",s)==1)search(s);
}
