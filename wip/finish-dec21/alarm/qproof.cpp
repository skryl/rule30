#define main oldmain
#include "xproof.cpp"
#undef main
int main(int ac,char**av){
 init();string w,v;cin>>w;
 int i=0;int k=atoi(av[1]);
 while(cin>>v){
   string s=best(w,v,k,"qport"+to_string(i));
   int t=0;while(t<s.size()&&s[t]==T[(27+t)%29])t++;
   cout<<i++<<" "<<w.size()<<" "<<s.size()<<" "<<t<<" "<<s.substr(t,23)<<endl;
 }
}
