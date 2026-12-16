#define main fringe_main
#include "fringe.cpp"
#undef main
string emit(int p,string w){
 string v;
 do{
  int q=p;
  for(char c:w){
   if(c=='3')p=(p+1)%5;
   else{
    v+='0'+(p+(c=='0'?0:c=='2'?1:2))%5;
    if(c=='4')v+='0'+(p+3)%5;
   }
  }
  if(p==q)break;
 }while(v.size()<0);
 return v;
}
string step(string p,string w,double &f){
 for(char q:p){
  int d=count(w.begin(),w.end(),'3')%5?5:1;
  string x=d==5?w+w+w+w+w:w;
  string y=emit(q-'0',x);if(y.empty())return "";
  w=prim(y);f*=double(y.size())/(d*w.size());
  if(w.size()>180)return "";
 }
 return w;
}
void test(string p,int depth){
 unordered_map<string,pair<string,double>>seen;
 set<string>cycles;
 auto map=[&](string w){
  auto it=seen.find(w);if(it!=seen.end())return it->second;
  double f=1;string y=step(p,w,f);
  return seen[w]=make_pair(y,f);
 };
 int n=1;for(int i=0;i<depth;i++)n*=5;
 for(int i=0;i<n;i++){
  string w="";for(int j=i;j;j/=5)w+='0'+j%5;if(!i)w="0";
  if(prim(w)!=w||seen.count(w))continue;
  vector<string>x;vector<double>g{1.};
  while(w.size()&&!seen.count(w)&&x.size()<24){
   x.push_back(w);auto[y,f]=map(w);g.push_back(g.back()*f);w=y;
  }
  if(w.size()){
   auto it=find(x.begin(),x.end(),w);
   if(it!=x.end()){
    int j=it-x.begin();
    double h=g.back()/g[j];
    if(h!=1||x.size()>j+1||count(w.begin(),w.end(),'3')>0){
     cout<<p<<" "<<h<<" ";for(auto i=it;i!=x.end();i++)cout<<*i<<" ";cout<<endl;
    }
   }
  }
 }
 cerr<<p<<" "<<seen.size()<<endl;
}
int main(int argc,char**argv){
 string p;set<string>seen;while(cin>>p){
 for(int j=0;j<p.size();j++){
  auto u=rot(p,j,0);if(seen.insert(u).second)test(u,atoi(argv[1]));
 }
 }
}
