#define main lagmain
#include "delay.cpp"
#undef main
int K,limit,plim;string P;
struct Data{int i;string w;int key(){return i*ms+S[w.size()]+code(w);}int step(){
 int p=P[i]-'0';string y;y.reserve(w.size()+5);for(auto d:w){if(d=='3')p=(p+(rev?4:1))%5;else if(d=='4'){y+='0'+(p+(rev?3:2))%5;y+='0'+(p+(rev?2:3))%5;}else y+='0'+(p+"021"[d-'0']-'0')%5;}
 if(++i==K)i=0;w.swap(y);return p;}};
int uniform=0;set<string>sent;
void show(Data x){
 int k=x.i;string w=x.w,q;int peak=0;
 do{peak=max(peak,(int)x.w.size());q+=char('0'+x.step());if(q.size()>25000)return;}while(x.i!=k||x.w!=w);
 if(k){int j=K-k;rotate(q.begin(),q.begin()+j,q.end());for(int t=0;t<j;t++)x.step();}
 string z;while(z.size()<q.size())z+=P;
 if(q==z){uniform++;if(!plim)return;}
 if(!sent.insert(q).second&&q!=z)return;
 ++hits;int lag=(z+z).find(q);
 if(q!=z&&lag>=0)novel++;
 if(hits<=limit||lag>0)cout<<(q==z?"fixed":"edge")<<" "<<rev<<" "<<K<<" "<<P<<" "<<q<<" "<<x.w<<" "<<peak<<" "<<lag<<endl;
}
void trace(Data a){stk.clear();while(1){int k=a.key();if(vis[k]){if(vis[k]==1)show(a);break;}vis[k]=1;stk.push_back(k);all++;
 int j=0;while(1){ticks++;a.step();if(a.w.empty()||a.w.size()>cap){death++;goto done;}if(a.w.size()<=M)break;if(j++==age){more++;goto done;}}}
 done:for(auto k:stk)vis[k]=2;}
int main(int argc,char**argv){J=1;M=atoi(argv[1]);int modes=atoi(argv[2]);cap=atoi(argv[3]);age=atoi(argv[4]);limit=atoi(argv[5]);plim=atoi(argv[6]);init();
 while(cin>>P){K=P.size();for(rev=0;rev<=1;rev++)if(modes&(1<<rev)){
 vis.assign(ms*K,0);uniform=0;sent.clear();all=ticks=death=more=hits=novel=0;
 for(int n=1;n<=M;n++)for(int v=0;v<b5[n];v++){auto w=digits(v,n);for(int i=0;i<K;i++)if(!vis[i*ms+S[n]+v])trace({i,w});}
 cerr<<P<<" r="<<rev<<" states="<<all<<" ticks="<<ticks<<" more="<<more<<" fixed="<<uniform<<" edges="<<hits<<" lag="<<novel<<endl;
 }}
}
