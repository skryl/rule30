#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
template<class T> inline T tick(T x,U b){
 return (x<<1|b)^(x|x>>1);
}
template<class T> inline T M(T x){
 x=x<<12|1992;
 for(int j=0;j<10;j++){x=tick(x,0);x=tick(x,1);x=tick(x,1);}
 return x;
}
const U F[][8]={
 {0x80073757,0x1397c353f},
 {0x480073757,0x2b3397c353f,0xfc80073757,0x39b397c353f},
 {0x8f397c353f,0x9c880073757,0xc8f397c353f,0xdc880073757},
 {0x90e24073757,0x140c57c353f,0xb5450073757,0x1045997c353f},
 {0x33d450073757,0x16ce5997c353f,0x2dc8e24073757,0x15fc0c57c353f,0x3e3d450073757,0x364e5997c353f,0x3268e24073757,0x2b7c0c57c353f},
 {0x366eb3397c353f,0xd490fc80073757,0x8d779b397c353f,0xffac0480073757,0x926eb3397c353f,0x4890fc80073757,0xa0779b397c353f,0x792c0480073757},
};
const int widths[]={33,42,44,45,50,56};
const int sizes[]={2,4,4,4,8,8};
inline int hit(U x,int j){
 x&=(1ULL<<widths[j])-1;
 for(int k=0;k<sizes[j];k++)if(x==F[j][k])return k;
 return -1;
}
inline int arrive(U x,int j,int T,int *t){
 for(int i=0;i<=T;i++){
  int k=hit(x,j);
  if(k>=0){*t=i;return (k-i+8*T)%sizes[j];}
  x=M(x);
 }
 return -1;
}
