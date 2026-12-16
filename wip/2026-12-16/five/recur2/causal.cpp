#define main ignored
#include "return.cpp"
#undef main
const int MAX=2043;
struct Node{int x,y;};
struct Bank{int n[4];Node path[4][100];};
int main(int argc,char**argv){
 for(int k=0;k<4;k++){cin>>W[k];for(int i=0;i<L;i++)Z[k][i+1]=Z[k][i]+(W[k][i]=='1'?((P[k]+i)%5==3?1:5):0);}
 int mode=atoi(argv[1]);int cap=atoi(argv[2]);
 static int A[4][10210],C[4][10210]; int count=0;
 for(int k=0;k<4;k++)for(int x=3;x<L-3;x++){
   if((P[k]+x)%5!=3)continue;
   for(int a=0;a<2;a++)for(int b=0;b<2;b++){
    bool good=true;int i=2*a+b,prev=mode==1?(!a&&!b):(a^((1-k%2)&b));
    if(mode==1)prev=(a==(1-k%2)&&!b);
    if(mode==2)prev=(a==(1-k%2));
    for(int n=0;n<=2;n++){
     bool expected=mode==1?n==0:mode==2?n==0:n==1;
     if(W[k][x+(prev+b)-n]!=char('0'+expected))good=false;
    }
    if(good)A[k][x]|=1<<i;
    if(W[k][x]=='0'+b)C[k][x]|=1<<i;
   }
 }
 static int b0[4][MAX],b1[4][MAX];static Node N[4][MAX][30];static int highest[4][MAX];
 for(int d=1;d<=cap;d++){
   memset(b0,0,sizeof b0);memset(b1,0,sizeof b1);memset(highest,0,sizeof highest);
   for(int k=0;k<4;k++){
    for(int x=5*d+3;x<L-3;x++)if((A[k][x]&1)&&(A[k][x-5*d]&4)){
      int m=max(Z[k][x],Z[k][x-5*d]+5*d);
      for(int t=x-5;t>=3;t-=5){
       if(!(A[k][t]&2)||t<5*d+3||!(A[k][t-5*d]&8))continue;
       int e=(x-t)/5,j=highest[k][e];
       int v=max(m,max(Z[k][t]+x-t,Z[k][t-5*d]+x-t+5*d));
       if(j&&v>=N[k][e][j-1].y&&x==N[k][e][j-1].x)continue;
       if(j>=30){cerr<<"big";abort();}
       N[k][e][j]={x,v};highest[k][e]++;
      }
    }
   }
   for(int e=1;e<=cap;e++){
    if(!highest[0][e]||!highest[1][e]||!highest[2][e]||!highest[3][e])continue;
    count++;
    Node p[4];int q[4]={};
    bool ok=true;for(int k=0;k<4;k++){
     for(int x=5*(d+e);x<L;x++){
      if((C[k][x]&1)&&(C[k][x-5*d]&4)&&(C[k][x-5*e]&2)&&(C[k][x-5*d-5*e]&8)){q[k]=x;break;}
     }
     if(!q[k])ok=false;
    }
    if(!ok)continue;
    int t=0;
    for(int pass=0;pass<100;pass++){
     int b=t;
     for(int k=0;k<4;k++){
      int v=INT_MAX;
      for(int j=0;j<highest[k][e];j++){
       auto n=N[k][e][j];if(n.x>=t&&n.x>q[k]&&n.y<v){v=n.y;p[k]=n;}
      }
      if(v==INT_MAX){ok=false;break;}
      t=v;
     }
     if(!ok)break;
     if(t==b){
      cout<<mode<<" "<<d<<" "<<e;
      for(int k=0;k<4;k++)cout<<" "<<q[k]<<","<<p[k].x<<"->"<<p[k].y;
      cout<<endl;break;
     }
    }
   }
 }
 cerr<<"count="<<count<<endl;
}
