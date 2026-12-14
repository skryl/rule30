#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using V=uint32_t;using B=uint8_t;
const U A=0x5555555555555555ull;
U lift(U q,V n,V x){
 U v=x;
 for(V i=1;i<n;i++){
    V s=q&3;
    x=(s==0?-x:s==1?x+1:-1-x)&3;
    v|=U(x)<<(2*i);q>>=2;
 }
 return v;
}
string ws(int x,int n){
 string s;
 for(int i=0;i<n;i++)s+=to_string((x>>(2*i))&3);
 return s;
}
int main(int argc,char**argv){
 V k=atoi(argv[1]),T=atoi(argv[2]),d=k-1;
 vector<U>S={0,1,2,3};V W=1<<(2*k),D=W/4;vector<V>need(W);need={21,42};
 for(V t=1;t<=T&&need.size();t++){
  if(t>1){
   vector<U>N;
   for(U q:S)for(V x=0;x<4;x++)N.push_back(lift(q,t,x));
   sort(N.begin(),N.end());N.erase(unique(N.begin(),N.end()),N.end());N.shrink_to_fit();swap(N,S);
  }
  if(argc>3&&t<atoi(argv[3]))continue;
  cerr<<"t "<<t<<" traces "<<S.size()<<" states "<<D*S.size()<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
  vector<array<V,4>> E(S.size());
  for(V j=0;j<S.size();j++)for(int x=0;x<4;x++){
   U z=lift(S[j],t,x);
   E[j][x]=lower_bound(S.begin(),S.end(),z)-S.begin();
   if(E[j][x]>=S.size()||S[E[j][x]]!=z){cerr<<"bad"<<endl;return 1;}
  }
  size_t SZ=S.size()*D;
  vector<V> pts(SZ);
  for(V j=0;j<S.size();j++)for(V q=0;q<D;q++){
   V y=j;array<U,10> p={S[j]};for(int i=0;i<d;i++)p[i+1]=S[y=E[y][(q>>(2*i))&3]];
   V v=j*D+q;
   pts[v]=E[j][q&3]*D+(q>>2);
  }
  vector<V>remain;int mx=0;vector<B> masks(SZ);U Tmask=((1ull<<(2*t))-1)&A;
  for(V w:need){
    V Q=0;
    for(V j=0;j<S.size();j++){
      U r=Tmask;U f=S[j]^(A*(w&3));r&=~(f|f>>1);if(!r){Q+=D;continue;}
      for(V q=0;q<D;q++){
        V y=j;U z=r;
        for(int i=0;i<d&&z;i++){U val=S[y=E[y][(q>>(2*i))&3]]^(A*(w>>(2*(i+1))&3));z&=~(val|val>>1);}
        if(z)masks[j*D+q]=1;else Q++;
      }
    }
    int steps=0;
    for(;;){
      V K=0;
      for(V v=0;v<SZ;v++)if(!masks[v]){
        auto p=pts[v];
        if((masks[p]&&masks[p+D/2])||(masks[p+D/4]&&masks[p+3*D/4])){masks[v]=1;K++;}
      }
      if(!K)break;
      Q-=K;steps++;
    }
    if(Q)remain.push_back(w);else mx=max(mx,steps);cerr<<"w "<<w<<" n "<<Q<<" fraction "<<double(Q)/SZ<<endl;
    fill(masks.begin(),masks.end(),0);
  }
  cout<<t<<" "<<remain.size()<<" "<<mx;
  if(remain.size()<=32)for(V v:remain)cout<<" "<<ws(v,k);
  cout<<endl;need.swap(remain);
 }
}
