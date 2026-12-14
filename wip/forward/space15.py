s=open('pairs15.cc').read()
i=s.index(' void record');j=s.index(' void go')
new=r''' int rank[256],NAND=228;
 int cover[256][256]={},total=0;
 void info(){
  for(int i=0;i<256;i++){
    int v=0;for(int j=0;j<8;j+=2)v|=1<<(i>>j&3);
    rank[i]=__builtin_popcount(v);
  }
 }
 void record(int code0,int n,u w){
  ++cnt[code0];
  if(rank[code0]<3)return;
  State left;
  for(int j=0;j<n;j++){
   if(!(w>>j&1)){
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
    if(c>=0&&c!=code0&&rank[c]>=3&&!cover[code0][c]++){
     cout<<code0<<" "<<c<<" "<<j<<" "<<show(w,n)<<"\n";
     total++;
    }
   }
   int x=w>>j&1;
   for(int i=0;i<4;i++){
    int q=left.lo[i];left.hi[i]=nxt[left.hi[i]][y[x][q]];left.lo[i]=f[x][q];
   }
  }
 }
'''
s=s[:i]+new+s[j:]
s=s.replace('E h;h.init();','E h;h.info();')
open('space15.cc','w').write(s)
