#include <algorithm>
#include <vector>
#include <array>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <set>
#include <map>
using namespace std;
constexpr int W=16, SIZE=1<<W, MASK=SIZE-1, TOP=SIZE/2;
inline int tick(int x,int c) {return ((2*x+c)^(x|x>>1))&MASK;}
inline int cue(int x){return (x&255)==45?1:(x&255)==234?2:0;}
int marks[SIZE],gen=0;
using V=vector<int>;
bool step(V &S,V &T,int op,int &b) {
 b=-1;
 T.clear();
 if (++gen>2000000000){gen=1;memset(marks,0,sizeof(marks));}
 for (int x:S){
  if(!op){if(b>=0&&b!=(x&1))return false;b=x&1;}
  int y=tick(x,op);
  if(marks[y]!=gen){T.push_back(y);marks[y]=gen;}
  if(!(x&TOP)){y^=TOP;if(marks[y]!=gen){T.push_back(y);marks[y]=gen;}}
 }
 if(b<0)b=0;
 S.swap(T);return true;
}
bool run(V &S,int c,int n,int &q,int start=0){
 V T;q=0;
 for (int t=0;t<n;t++) {
  int b;
  if(!step(S,T,(c>>t)&1,b))return false;
  q|=b<<t;
  if(t<n-1&&start>=0&&any_of(S.begin(),S.end(),[](int x){return cue(x)!=0;}))return false;
 }
 sort(S.begin(),S.end());
 return true;
}
void show(const V&S){
 int all=65535,one=0;for(int x:S){all&=x;one|=x;}
 printf("%lu ",S.size());for(int i=0;i<W;i++)putchar((all>>i&1)?'1':(one>>i&1)?'.':'0');
}
V B0(){
 V S;for(int x=0;x<SIZE;x++)if((x&1023)==1002)S.push_back(x);
 return S;
}
