#include<bits/stdc++.h>
using namespace std;
struct Image{string q,v;};
struct Run {
 string phases;
 bool rev;
 unordered_map<string,array<Image,5>> table;
 Image map(const string&p,char c){
  string x=p,w(1,c);
  for(char&z:x){
   string v;int q=z-'0';
   for(char a:w){
    if(a=='3')q=(q+(rev?4:1))%5;
    else if(a=='4'){
     v+='0'+(q+(rev?3:2))%5;
     v+='0'+(q+(rev?2:3))%5;
    } else v+='0'+(q+(a=='0'?0:a=='2'?1:2))%5;
   }
   w.swap(v);z='0'+q;
  }
  return {x,w};
 }
 Image act(string w){
  string q=phases,v;
  for(char c:w){
   if(table.size()<150000){
    auto&e=table[q][c-'0'];if(e.q.empty())e=map(q,c);q=e.q;v+=e.v;
   }else{auto e=map(q,c);q=e.q;v+=e.v;}
  }
  return {q,v};
 }
 unordered_map<string,string> hits;
 int best=0,peak=0;
 void test(string w,int limit){
  unordered_map<string,int>seen;
  for(int k=0;k<=limit;k++){
   while(w.size()&&w[0]=='4')w.erase(0,1);
   if(w.size()>1000||!w.size())return;
   if((int)w.size()>peak)peak=w.size();
   if(seen.count(w)){
    auto e=act(w);
    if(k-seen[w]==1&&(hits.count(e.q)==0||hits[e.q].size()>w.size()))hits[e.q]=w;
    return;
   }
   if(k>best){best=k;if(best>=15)cerr<<"long "<<rev<<" "<<k<<" "<<w.substr(0,40)<<" "<<w.size()<<endl;}
   seen[w]=k;
   auto e=act(w);w.swap(e.v);
  }
 }
 void search(int depth,int lim,int cap){
  int n=1;for(int k=0;k<depth;k++)n*=5;
  for(int i=0;i<n;i++){
   string w="";for(int x=i;x;x/=5)w+='0'+x%5;
   if(w.size()&&w[0]!='4')test(w,cap);
  }
  mt19937 gen(42442);
  for(int i=0;i<lim;i++){
   string w(10+gen()%50,'0');
   for(char&c:w)c+=gen()%5;
   test(w,cap);
  }
  cerr<<"r "<<rev<<" best "<<best<<" peak "<<peak<<" hits "<<hits.size()<<" maps "<<table.size()<<endl;
  for(auto&[p,w]:hits)cout<<rev<<" "<<phases<<" "<<p<<" "<<w<<"\n";
 }
};
int main(int argc,char**argv){
 Run r={argv[1],(bool)atoi(argv[2])};
 r.search(atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
}
