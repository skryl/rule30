#include<bits/stdc++.h>
using namespace std;
using ll=uint64_t;
int K=6,steps=300,window=90,maxq=40,plans=0;
ll b5[28]={1};
ll encode(string s){ll q=0;for(auto c=s.rbegin();c!=s.rend();c++)q=q*5+*c-'0';return q;}
string dec(ll q){string s;for(int j=0;j<K;j++){s+='0'+q%5;q/=5;}return s;}
struct Im{int q; string w;};
static constexpr int CH=4;
array<Im,5> tab[2][CH+1][626];
int go[32][5];
void init(){
 for(int i=1;i<28;i++)b5[i]=b5[i-1]*5;
 for(int a=1;a<32;a++)for(int q=0;q<5;q++){
  int b=0;if(a&1)b|=1<<q;if(a&2)b|=1<<((q+2)%5);if(a&4)b|=1<<((q+1)%5);if(a&16)b|=1<<((q+2)%5)|1<<((q+3)%5);if(a&8||b&8)b=0;go[a][q]=b;
 }
 for(int r:{0,1})for(int n=1;n<=CH;n++)for(int q=0;q<b5[n];q++)for(int d=0;d<5;d++){
  string w(1,'0'+d);int Q=0;
  for(int j=0;j<n;j++){
   int p=q/b5[j]%5;string y;
   for(char c:w){if(c=='3')p=(p+(r?4:1))%5;else if(c=='4'){y+=char('0'+(p+(r?3:2))%5);y+=char('0'+(p+(r?2:3))%5);}else y+=char('0'+(p+"021"[c-'0']-'0')%5);}
   w.swap(y);Q+=p*b5[j];
  }
  tab[r][n][q][d]=Im{Q,w};
 }
}
ll act(ll q,char d,bool rev,string&v){
 string w(1,d);v.clear();ll y=q;
 for(int i=0;i<K;i+=CH){
  int n=min(K-i,CH),s=q/b5[i]%b5[n],x=s;v.clear();
  for(char c:w){auto&e=tab[rev][n][s][c-'0'];s=e.q;v+=e.w;}
  y+=(s-x)*b5[i];if(v.empty())return y;
  w.swap(v);
 }
 v.swap(w);return y;
}
int allowed(ll q){int m=0;for(int a=1;a<32;a++)if(!(a&8)&&a&~m){int b=a;ll p=q;for(int i=0;i<K&&b;i++,p/=5)b=go[b][p%5];if(b&&(b&~a)==0)m|=a;}return m;}
struct Node{ll q; int f; string w;};
struct Seq{vector<Node>v;string reconstruct(int k){string b;while(k){auto&t=v[k];b+=t.w;k=t.f;}reverse(b.begin(),b.end());return b;}int find(ll q){for(int i=0;i<v.size();i++)if(v[i].q==q)return i;return -1;}};
long long visits=0,walks=0,closed=0,hits=0;
Seq x[2];
void report(ll P,ll S,string w){
 string v,u;ll q=P;for(char c:w){q=act(q,c,0,v);u+=v;}
 assert(q==S);if(++hits<=1500)cout<<dec(P)<<" "<<dec(S)<<" "<<w<<" "<<u<<endl;
}
void search(ll P,ll S,int limbs){
 if(P==S)return;
 plans++;
 for(int r:{0,1}){x[r].v.clear();x[r].v.push_back(Node{r?S:P,0,""});}
 for(int i=0;i<maxq&&(i<x[0].v.size()||i<x[1].v.size());i++)for(int r:{0,1}){
  auto&a=x[r];auto&b=x[1-r];if(i>=a.v.size())continue;visits++;ll p=a.v[i].q;
  for(auto c:{'0','1','2','4'}){
   string w,y,v;ll q=act(p,c,r,w);if(w.empty()||w[0]!=c)continue;
   int j=1;
   while(j<w.size()&&j<=steps&&w.size()-j<=window){
    int k=b.find(q);if(k>=0){int m=0;for(int z=j;z<w.size();z++)m|=1<<(w[z]-'0');if((m&~allowed(q))==0){string l=a.reconstruct(i)+w.substr(0,j),t=b.reconstruct(k);if(r)swap(l,t);reverse(t.begin(),t.end());report(P,S,l+t);}}
    q=act(q,w[j++],r,v);w+=v;walks++;
   }
   if(j!=w.size()||a.find(q)>=0)continue;
   closed++;int l=a.v.size();a.v.push_back({q,i,string(w.rbegin(),w.rend())});int k=b.find(q);if(k>=0){string h=a.reconstruct(l),t=b.reconstruct(k);if(r)swap(t,h);reverse(t.begin(),t.end());report(P,S,h+t);}
  }
 }
}
void gen(int a,int m,int i,ll q,int many){
 if(i==K){if(a==m&&many){ll h=q/5+(q%5)*b5[K-1];search(q,h,a);}return;}
 for(int p=0;p<5;p++){int t=go[m][p];if(t)gen(a,t,i+1,q+p*b5[i],many+(m>>4));}
}
int main(int argc,char**argv){init();K=atoi(argv[1]);steps=atoi(argv[2]);window=atoi(argv[3]);maxq=atoi(argv[4]);if(argc>5){for(int i=5;i<argc;i++){string s=argv[i];K=s.size();ll q=encode(s);search(q/ b5[K-1]+(q%b5[K-1])*5,q,0);}}else for(int a=1;a<32;a++)if(!(a&8)&&__builtin_popcount(a)>=2)gen(a,a,0,0,0);cerr<<"K="<<K<<" plans="<<plans<<" visits="<<visits<<" closed="<<closed<<" walks="<<walks<<" hits="<<hits<<endl;}
