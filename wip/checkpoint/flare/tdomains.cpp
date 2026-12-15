#include <bits/stdc++.h>
using namespace std;
int main(int argc,char **argv){
 int nmax=atoi(argv[1]);
 for(int n=1;n<=nmax;n++){
   int m=(1<<n)-1,nn=1<<(2*n);
   auto rot=[&](int a){ return (a>>1)|((a&1)<<(n-1));};
   auto step=[&](int c){ int b=c>>n,a=c&m;return (a<<n)|(rot(a)^(a|b));};
   vector<uint8_t> seen(nn);
   int num=0,maxL=0,maxD=0;
   vector<int> stack;
   for(int j=0;j<nn;j++){
     if (seen[j])continue;
     int u=j;stack.clear();
     while(!seen[u]){seen[u]=1;stack.push_back(u);u=step(u);}
     if(seen[u]==1){
       int k=find(stack.begin(),stack.end(),u)-stack.begin();
       int L=stack.size()-k;maxD=max(maxD,k);
       vector<int> cycle(stack.begin()+k,stack.end());
       // avoid cyclic temporal copies and smaller periods
       int v=*min_element(cycle.begin(),cycle.end()),w=v;
       bool use=true;
       for(int i=1;i<n;i++){
         w=rot(w&m)|(rot(w>>n)<<n);
         if(w<=v){use=false;break;}
       }
       if(use){
         maxL=max(maxL,L);
         num++;
         cout<<n<<" "<<L<<" "<<v;
         int x=v;
         for(int i=0;i<L;i++){
             cout<<" "<<(x&m);
             x=step(x);
         }
         cout<<"\n";
       }
     }
     for(int s: stack)seen[s]=2;
   }
   cerr<<n<<" num "<<num<<" max length "<<maxL<<" D "<<maxD<<endl;
 }
}
