#include<bits/stdc++.h>
using namespace std;
using ll=long long;
int J,M,cap,age,ms,qs,rev;
int b5[16]={1},S[16];
string digits(int v,int n){string w(n,'0');while(n){w[--n]+=v%5;v/=5;}return w;}
int code(string_view w){int n=0;for(auto c:w)n=n*5+c-'0';return n;}
int alph(string_view w){int m=0;for(auto d:w)m|=1<<(d-'0');return m;}
int gm[32][5];vector<int>allow;
void init(){for(int i=0;i<13;i++){b5[i+1]=b5[i]*5;S[i+1]=S[i]+b5[i];}
 ms=S[M+1];qs=b5[J];allow.resize(qs);
 for(int a=1;a<32;a++)for(int q=0;q<5;q++){
  int b=0;if(a&1)b|=1<<q;if(a&2)b|=1<<((q+2)%5);if(a&4)b|=1<<((q+1)%5);if(a&16)b|=1<<((q+2)%5)|1<<((q+3)%5);if(a&8||b&8)b=0;gm[a][q]=b;
 }
 for(int v=0;v<qs;v++){
  auto s=digits(v,J);for(int a=1;a<32;a++)if(!(a&8)){
   int b=a;for(char c:s)b=gm[b][c-'0'];if(b&&!(b&~a))allow[v]|=a;
  }
 }
}
struct State{int q;string w;int key(){return q*ms+S[w.size()]+code(w);}bool next(){
 int p=q/b5[J-1],v=p,n=0;
 string y;y.reserve(w.size()+7);for(char d:w){if(d=='3')v=(v+(rev?4:1))%5;else if(d=='4'){y+='0'+(v+(rev?3:2))%5;y+='0'+(v+(rev?2:3))%5;}else y+='0'+(v+"021"[d-'0']-'0')%5;}
 q=q%b5[J-1]*5+v;w.swap(y);return w.size()&&w.size()<=cap&&(alph(w)&~allow[q]);
 }};
ll all=0,death=0,ticks=0,more=0,hits=0,novel=0;set<pair<string,string>>cycles;
vector<int>stk;
vector<unsigned char>vis;
void print(State a){int q=a.q;string w=a.w,s,t,r;int n=0,peak=0;
 do{r+=char('0'+a.q/b5[J-1]);s+=a.w;peak=max(peak,(int)a.w.size());a.next();n++;if(n>1000000)return;}while(a.q!=q||a.w!=w);
 if(r.find_first_not_of(r[0])==string::npos)return;
 hits++;auto x=s+s;string rep=s;for(int i=1;i<s.size()&&i<200;i++)if(x.compare(i,s.size(),rep)<0)rep=x.substr(i,s.size());
 int d=gcd(n,J);if(!cycles.insert({rep,to_string(d)}).second)return;
 if(d==1)novel++;
 cout<<"cycle "<<J<<" "<<rev<<" "<<n<<" "<<d<<" "<<peak<<" "<<s.size()<<" "<<r<<" "<<w<<endl;
}
void follow(State a){stk.clear();while(1){int k=a.key();if(vis[k]){if(vis[k]==1)print(a);break;}vis[k]=1;stk.push_back(k);all++;
 int j=0;while(1){ticks++;if(!a.next()){death++;goto done;}if(a.w.size()<=M)break;if(j++==age){more++;goto done;}}}
 done:for(auto k:stk)vis[k]=2;}
int main(int argc,char**argv){J=atoi(argv[1]);M=atoi(argv[2]);rev=atoi(argv[3]);cap=atoi(argv[4]);age=atoi(argv[5]);init();vis.resize(ms*qs);for(int n=1;n<=M;n++){
 for(int v=0;v<b5[n];v++){auto w=digits(v,n);int a=alph(w);for(int q=0;q<qs;q++)if((a&~allow[q])&&!vis[q*ms+S[n]+v])follow({q,w});}
 cerr<<"J="<<J<<" m="<<n<<" seeds="<<all<<" ticks="<<ticks<<" long="<<more<<" hits="<<hits<<" unique="<<cycles.size()<<" prime="<<novel<<endl;}}
