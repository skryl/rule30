#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
constexpr int T=14;
constexpr U mask=(1u<<T)-1;
U pr(U x){x^=x<<1;x^=x<<2;x^=x<<4;x^=x<<8;x^=x<<16;return x;}
uint64_t hash64(uint64_t v){
 v^=v>>27; v*=0x3c79ac492ba7b653; v^=v>>33; v*=0x1c69b3f74ac4ae35;return v^(v>>27);
}
struct R{
 U y=0,m=0;
 U h=0,o=0;
 void step(R& r,int b)const{
  r.m=((h<<1)|1)&mask;
  r.y=(pr(o<<1)^(-U(b)))&r.m;
  U exact=(r.m&m)|r.y|y;
  r.h=(exact^(exact+1))>>1;
  r.o=(r.y|y)&r.h;
 }
 void rem(int n){y>>=n;m>>=n;o>>=n;h>>=n;}
 int diff(const R& v)const{
  U d=((y^v.y)&m&v.m)|((o^v.o)&h&v.h);
  return d?__builtin_ctz(d):T;
 }
 int agree(const R& v)const{
  U d=((y^v.y)&v.m)|((o^v.o)&v.h)|(~m&v.m)|(~h&v.h);
  return d?__builtin_ctz(d):T;
 }
};
constexpr int N=8;
using Big=__uint128_t;
string path(Big x,int k){string s;for(int i=0;i<k;i++)s+='0'+int((x>>i)&1);return s;}
struct S{
 R a[N];Big w;int score=0;
 bool step(S& r,int b,int i)const{
  U same=mask;
  for(int k=0;k<N;k++){
   a[k].step(r.a[k],b);const auto &v=r.a[k];
   same&=v.h & v.m & ~(v.o^r.a[0].o) & ~(v.y^r.a[0].y);
  }
  int skip=__builtin_ctz(~same);if(skip==T)return false;
  for(int k=0;k<N;k++)r.a[k].rem(skip);
  for(int k=0;k<N;k++){
   const auto &y=r.a[k];
   for(int j=0;j<k;j++)if(y.diff(r.a[j])==T)return false;
  }
  r.w=w|(Big(b)<<i);
  return true;
 }
 int rank(const S& target,int &code)const{
  int count=0,sum=0,near=0,v=0;code=0;
  for(int k=0;k<N;k++){
   int best=0,gr=-1;
   for(int j=0;j<N;j++){
    int d=a[k].agree(target.a[j]);if(d>best)best=d;
    if(d==T){gr=j;break;}
   }
   if(gr>=0){v|=1<<gr;code|=gr<<(3*k);}
   count+=gr>=0;
   sum+=min(9,best);
   near+=min(12,__builtin_popcount(a[k].m));
  }
  if(v!=255)code=-1;
  return __builtin_popcount(v)*42+count*2+sum*3+near;
 }
 uint64_t id()const{
  uint64_t v=0;
  for(auto& r:a)v=hash64(v+(r.y|(uint64_t(r.m)<<T)|(uint64_t(r.o)<<(2*T))|(uint64_t(r.h)<<(3*T))));
  return v;
 }
};
int main(int argc,char**argv){
 int a=atoi(argv[1]),b=atoi(argv[2]),m=atoi(argv[3]);
 int width=argc>4?atoi(argv[4]):10000,depth=argc>5?atoi(argv[5]):58;
 S start;start.w=0;
 for(int i=0;i<N;i++){
  int p=atoi(argv[6+i]);
  for(int j=0;j<=a;j++){R r;start.a[i].step(r,(p>>j)&1);start.a[i]=r;}
 }
 vector<S> cur={start},next;
 unordered_set<int> hits;
 mt19937 rng(412);
 unordered_set<uint64_t> seen;seen.reserve(width*5);
 for(int d=0;d<depth;d++){
  next.clear();
  bool local=cur.size()>=width;
  if(local)seen.clear();
  int best=0;
  for(auto& s:cur)for(int k=0;k<=1;k++){
   S r;if(!s.step(r,k,d))continue;
   if(!seen.insert(r.id()).second)continue;
   int code;
   r.score=r.rank(start,code);
   if(code!=-1&&hits.insert(code).second){
     cout<<"hit "<<a<<" "<<b<<" "<<m<<" n "<<d+1<<" code "<<code<<" w "<<path(r.w,d+1)<<endl;
   }
   best=max(r.score,best);r.score+=rng()%177;next.push_back(r);
  }
  if(next.size()>width){
   nth_element(next.begin(),next.begin()+width,next.end(),[](const S&x,const S&y){return x.score>y.score;});
   next.resize(width);
  }
  next.swap(cur);
  if(cur.empty())break;
  if(d%20==19)cerr<<a<<" "<<b<<" "<<m<<" at "<<d+1<<" "<<cur.size()<<" best "<<best<<endl;
 }
}
