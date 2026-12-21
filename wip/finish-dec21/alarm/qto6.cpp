#define main old_main
#include "back58.cpp"
#undef main
using V=array<int,6>;
struct Quad{V a,t; string w;};
struct H{size_t operator()(array<int,11> v)const{size_t y=64;for(int e:v)y=(y^e)*0x9ac23d4b71683454ULL;return y;}};
string op(int j){
 if(j<0)return "-";
 if(has(j,f0))return "0";
 if(has(j,f1))return "1";
 if(has(j,"2121"))return "X";
 return "-";
}
int main(int ac,char**av){
 init();W=atoi(av[1]);keep=atoi(av[2]);int R=atoi(av[3]);
 array<string,6> c;
 while(cin>>c[0]>>c[1]>>c[2]>>c[3]>>c[4]>>c[5]){
  map<string,int> best;
  for(int p=0;p<29;p++){
    vector<Quad> Q;
    for(int j:{0,1}){
     Quad a;a.w=string(1,'0'+j);
     for(int u=0;u<6;u++){
      auto q=go(j,{p,0,c[u]},0,false);
      a.a[u]=q.p<0?-1:add({q.p,0,q.v});a.t[u]=q.t;
     }
     Q.push_back(a);
    }
    unordered_set<array<int,11>,H>seen;
    int count=0;
    for(int i=0;i<Q.size()&&i<400000;i++){
      auto [x,t,w]=Q[i];
      auto [m,M]=minmax_element(t.begin(),t.end());
      if(*min_element(x.begin(),x.end())<0 || *M-*m>58 || w.size()>R)continue;
      bool conflict=false;
      for(int u:{0,1,4})for(int v:{2,3,5})if(x[u]==x[v]&&t[u]==t[v])conflict=true;
      if(conflict||!seen.insert({x[0],x[1],x[2],x[3],x[4],x[5],t[4]-t[0],t[5]-t[0],t[1]-t[0],t[2]-t[0],t[3]-t[0]}).second)continue;
      if(x[0]==x[1]&&t[0]==t[1]&&x[2]==x[3]&&t[2]==t[3])count++;
      if(t[0]==t[1]&&t[0]==t[4]&&t[2]==t[3]&&t[2]==t[5]){
       string g=op(x[0])+op(x[1])+op(x[2])+op(x[3]);
       if(g[0]==g[1]&&g[0]==op(x[4])[0]&&g[2]==op(x[5])[0]&&g[2]==g[3]&&g.find('-')==string::npos&&(g[0]!=g[2]||t[0]!=t[2])){
        string key=g+":"+to_string(t[2]-t[0]);
        if(!best.count(key)||best[key]>t[0]){
         best[key]=t[0];
         cout<<key<<" "<<p<<" "<<w<<" "<<t[0]<<" "<<t[2];
         for(int u:x)cout<<" "<<A[u].v.substr(0,24);
         cout<<endl;
        }
       }
      }
      for(int j:{0,1}){
        Quad z;bool valid=true;
        for(int u=0;u<6;u++){
         auto c=advance(x[u],j);
         if(c.v<0){valid=false;break;}
         z.a[u]=c.v;z.t[u]=t[u]+c.t;
        }
        if(valid){z.w=w+char('0'+j);Q.push_back(z);}
      }
      if(cache.size()>450000)cache.clear();
    }
    cerr<<p<<" "<<Q.size()<<" "<<A.size()<<" "<<count<<" "<<best.size()<<endl;
  }
 }
}
