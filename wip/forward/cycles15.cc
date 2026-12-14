#include <bits/stdc++.h>
using namespace std;
using ull=uint64_t;
unsigned advance(unsigned s,int x,int m){
 int f[2][3]={{0,2,2},{2,0,1}};
 unsigned z=0;
 for(int i=0;i<m;i++){
  int r=f[x][(s>>(2*i))&3];
  x=r==2;
  z|=r<<(2*i);
 }
 return z;
}
template<size_t n>struct Search{
 static constexpr size_t M=n==1?3:n==2?7:n==3?16:n==4?35:n==5?71:141;
 static constexpr size_t P=n==1?7:n==2?35:n==3?141:n==4?517:n==5?1792:5953;
 static constexpr unsigned MASK=(1<<(2*n))-1;
 int az;
 unordered_map<unsigned,int> idx;
 int ax[M],beg[M+1],lo[P],hi[P];
 int tr[2][P];
 Search(){
  vector<unsigned> states={0};idx[0]=0;
  for(size_t i=0;i<states.size();i++)
   for(int x=0;x<2;x++){
    unsigned t=advance(states[i],x,2*n);
    if(!idx.count(t)){idx[t]=states.size();states.push_back(t);}
   }
  if(states.size()!=P){cerr<<"P="<<states.size()<<"\n";exit(1);}
  sort(states.begin(),states.end(),[](unsigned a,unsigned b){return (a&MASK)<(b&MASK);});
  unordered_map<unsigned,int> ids;
  int u=0;
  for(int i=0;i<P;i++){
   int s=states[i]&MASK;
   if(!ids.count(s)){beg[u]=i;ax[u]=s;ids[s]=u++;}
   idx[states[i]]=i;
  }
  beg[u]=P;
  for(int i=0;i<P;i++){
   lo[i]=ids.at(states[i]&MASK);hi[i]=ids.at(states[i]>>(2*n));
   for(int x=0;x<2;x++)tr[x][i]=idx.at(advance(states[i],x,2*n));
  }
 }
 string show(unsigned s){
  string t;for(int i=0;i<n;i++)t+=char(48+((ax[s]>>(2*i))&3));return t;
 }
 std::mt19937_64 rnd{785309};
 int best_c=0,best_r=0;
 void trial(){
  int q[P],cnt[M]={},temp[M],g[M];
  iota(q,q+P,0);
  int intact=M;
  unsigned long long w=rnd();
  for(int l=1;l<=64;l++){
   int x=(w>>(l-1))&1;
   for(int i=0;i<P;i++)q[i]=tr[x][q[i]];
   if(l<4)continue;
   int size=0;
   for(int i=0;i<M;i++){
    int j=beg[i],z=q[j];
    for(++j;j<beg[i+1];j++)if(q[j]!=z)break;
    if(j==beg[i+1]){g[i]=z;size++;}else g[i]=-1;
   }
   if(size<3)continue;
   int rank=0;
   fill(cnt,cnt+M,0);
   for(int i=0;i<M;i++)if(g[i]>=0&&++cnt[lo[g[i]]]==3)temp[rank++]=lo[g[i]];
   for(int j=0;j<rank;j++){
    int t=temp[j];
    int seen[M]={},dd[M]={},a[M],r=0;
    for(int i=0;i<M;i++)if(g[i]>=0&&lo[g[i]]==t){
     int v=hi[g[i]];
     if(!seen[v]++)a[r++]=v;
     if(g[v]>=0&&lo[g[v]]==t)dd[v]++;
    }
    if(r>best_r){best_r=r;cout<<"rank "<<r<<" ";
    for(int z=0;z<l;z++)cout<<((w>>z)&1);cout<<"\n"<<flush;}
    if(r<3||r<best_c)continue;
    int c=0;
    for(int i=0;i<M;i++)if(!dd[i]&&g[i]>=0&&lo[g[i]]==t){
     int h=i;
     while(dd[h]==0&&g[h]>=0&&lo[g[h]]==t){
       dd[h]=-1;h=hi[g[h]];dd[h]--;
     }
    }
    for(int i=0;i<M;i++)if(dd[i]>0)c++;
    if(c>=3&&c>=best_c){
     best_c=c;
     cout<<"cycle "<<c<<" ";for(int z=0;z<l;z++)cout<<((w>>z)&1);
     cout<<" "<<show(t)<<" ";
     for(int i=0;i<M;i++)if(dd[i]>0)cout<<show(i)<<"->"<<show(hi[g[i]])<<",";
     cout<<"\n"<<flush;
    }
   }
   if(size==M&&rank==1&&cnt[temp[0]]==M){
    int z0=g[0],z1=-1,d=1;
    for(int i=1;i<M;i++)if(g[i]!=z0){
     if(z1<0)z1=g[i],d++;
     else if(g[i]!=z1){d++;break;}
    }
    if(d<=2)break;
   }
  }
 }
};
template<size_t n>void run(int count){Search<n> h;for(int i=0;i<count;i++)h.trial();}
int main(int argc,char**argv){
 int count=atoi(argv[2]);switch(atoi(argv[1])){case 2:run<2>(count);break;case 3:run<3>(count);break;case 4:run<4>(count);break;case 5:run<5>(count);break;case 6:run<6>(count);break;}
}
