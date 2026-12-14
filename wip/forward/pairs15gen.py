from pairs15 import *
s=open('lead15c.cc').read()
a=s[:s.index(' void go')]
a+='''
 static constexpr int N=NUM;
 const int targets[N][2]={TARGETS};
 bool active[256]={};int cnt[256]={},found[N]={};
 int code(u w,int n){
  State s;for(int j=0;j<n;j++){
   int x=w&1;w>>=1;
   for(int i=0;i<4;i++){
    int q=s.lo[i];s.hi[i]=nxt[s.hi[i]][y[x][q]];s.lo[i]=f[x][q];
   }
  }
  int a=0;for(int i=0;i<4;i++){
   if(s.lo[i]!=6||end[s.hi[i]]<1)return -1;
   a|=vectorMap(end[s.hi[i]])<<(2*i);
  }
  return a;
 }
 void init(){for(int i=0;i<N;i++)active[targets[i][0]]=1;}
 void record(int code0,int n,u w){
  ++cnt[code0];
  if(!active[code0])return;
  State left;
  for(int j=0;j<n;j++){
   State alt=left;
   for(int l=j;l<n;l++){
    int x=(w>>l&1)^(j==l);
    for(int i=0;i<4;i++){
     int q=alt.lo[i];alt.hi[i]=nxt[alt.hi[i]][y[x][q]];alt.lo[i]=f[x][q];
    }
   }
   int c=0;
   for(int i=0;i<4;i++){
    if(alt.lo[i]!=6||end[alt.hi[i]]<1){c=-1;break;}
    c|=vectorMap(end[alt.hi[i]])<<(2*i);
   }
   if(c>=0)for(int h=0;h<N;h++)if(targets[h][0]==code0&&targets[h][1]==c&&!found[h]++){
    cout<<h<<" "<<code0<<" "<<c<<" "<<j<<" "<<show(w,n)<<"\\n"<<flush;
    bool all=true;for(int b=0;b<N;b++)if(targets[b][0]==code0&&!found[b])all=false;
    if(all)active[code0]=0;
   }
   int x=(w>>j)&1;
   for(int i=0;i<4;i++){
    int q=left.lo[i];left.hi[i]=nxt[left.hi[i]][y[x][q]];left.lo[i]=f[x][q];
   }
  }
 }
'''.replace('NUM',str(len(updates))).replace('TARGETS',','.join('{%d,%d}'%(a,b)for name,a,b in entries()))
b=s[s.index(' void go'):]
b=b[:b.index('   if(!avail')]+'   record(s4,n,w);\n'+b[b.index('  }\n  skip:'):]
b=b[:b.index('int main')] +'''int main(int argc,char**argv){
 E h;h.init();h.limit=atoi(argv[1]);h.go(E::State(),0,0);
 int m=0;for(int i=0;i<256;i++){m+=h.cnt[i];if(h.cnt[i]&&h.active[i])cerr<<i<<":"<<h.cnt[i]<<" ";}cerr<<" count "<<m<<"\\n";
}
'''
open('pairs15.cc','w').write(a+b)
