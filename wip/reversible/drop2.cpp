#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;using V=uint32_t;
int n,P,T;U M;constexpr int D=18;constexpr U DM=(1ull<<D)-1;
U rot(U a,int i=1){if(!i)return a;return ((a>>i)|(a<<(T-i)))&M;}
U primitive(U b){b<<=1;b^=b<<1;b^=b<<2;b^=b<<4;b^=b<<8;b^=b<<16;b^=b<<32;return b;}
unordered_set<U> words;
void init(){
 vector<U>Q;
 auto add=[&](U a,U b){
    U x=a|(b<<D);
    if(words.insert(x).second)Q.push_back(x);
 };
 add(0,0);
 for(V i=0;i<Q.size();i++){
    U a=Q[i]&DM,b=Q[i]>>D;
    U c=primitive(b)&DM;add(c,a|c);c^=DM;add(c,a|c);
 }
 cerr<<"D "<<D<<" N "<<Q.size()<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
struct St{
 U a,b;
 bool operator==(const St&o)const{return a==o.a&&b==o.b;}
 bool valid()const{
    for(int i=0;i<T;i++)if(!words.count((rot(a,i)&DM)|((rot(b,i)&DM)<<D)))return false;
    return true;
 }
 St key()const{
    St e=*this;
    for(int i=1;i<T;i++){
      U c=rot(a,i);if(c<=e.a){U d=rot(b,i);if(c<e.a||d<e.b)e={c,d};}
    }
    return e;
 }
 void make(vector<St>&q,U free,U x,U c)const{
    if(!free){
      St v{x,c};if(v.valid())q.push_back(v);return;
    }
    int k=__builtin_ctzll(free);U z=1ull<<k;
    for(U y:{x,x|z}){
      if(k>=D-1){
       U d=(y>>(k-D+1))&DM,e=(c>>(k-D+1))&DM;
       if(!words.count(d|(e<<D)))continue;
      }
      make(q,free^z,y,c);
    }
 }
 vector<St> pred()const{
    U c=a^rot(a),x=b^a;
    if(x&~c)return {};
    U maybe=a&c;
    U free=maybe&rot(x);
    x|=maybe^free;
    vector<St>q;make(q,free,x,c);return q;
 }
};
struct Hash{U operator()(St x)const{U b=x.b*0x9e3779b97f4a7c15ull;return x.a^(b>>5)^b;}};
unordered_map<St,V,Hash> ids;
vector<St> Q;vector<int> dep;
void add(St x,int k){
 x=x.key();
 if(ids.emplace(x,Q.size()).second)Q.push_back(x),dep.push_back(k);
}
void calc(){
 U aa,bb;T=n*P;M=T==64?~0ull:(1ull<<T)-1;
 ifstream in("neck"+to_string(n));
 while(in>>aa>>bb){
    U a=0,b=0;for(int j=0;j<P;j++)a=(a<<n)|aa,b=(b<<n)|bb;
    if(a!=rot(a,2))add({a,b},0);
 }
 V lo=Q.size();vector<vector<V>>G(lo); cerr<<"n "<<n<<" P "<<P<<" T "<<T<<" M "<<M<<" seeds "<<Q.size()<<endl;
 V h=0,z=0;
 int md=-1;
 for(V i=0;i<Q.size();i++){
    if(dep[i]>md){md=dep[i];if(md<25||md%1000==0)cerr<<"depth "<<md<<" N "<<Q.size()-i<<" t "<<double(clock())/CLOCKS_PER_SEC<<endl;}
    auto a=Q[i].pred();
    for(auto s:a){
      if(s.a==rot(s.a,n))continue;
      if(h<5)cerr<<"step "<<dep[i]<<" "<<Q[i].a<<" "<<Q[i].b<<" -> "<<s.a<<" "<<s.b<<endl;
      h++;add(s,dep[i]+1);G.resize(Q.size());G[i].push_back(ids.at(s.key()));
    }
    if(Q.size()>1000000)break;
 }
 vector<V> live(Q.size(),1);while(1){
 V x=0;
 for(int i=Q.size()-1;i>=0;i--)if(live[i]){
  bool any=false;for(V j:G[i])any|=live[j];
  if(!any)live[i]=0,x++;
 }
 if(!x)break;
}
V good=accumulate(live.begin()+lo,live.end(),0);
if(good){ofstream out("drop"+to_string(n)+"-"+to_string(P));
 for(V i=0;i<Q.size();i++)if(live[i]){
  out<<i<<" "<<Q[i].a<<" "<<Q[i].b;
  for(V j:G[i])if(live[j])out<<" "<<j;
  out<<'\n';
 }
}
cout<<"good "<<good<<" ";cout<<n<<" "<<P<<" "<<Q.size()<<" "<<h<<" depth "<<md<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
 ids.clear();Q.clear();dep.clear();
}
int main(int argc,char**argv){
 init();for(int i=1;i+1<argc;i+=2){n=atoi(argv[i]);P=atoi(argv[i+1]);calc();}
}
