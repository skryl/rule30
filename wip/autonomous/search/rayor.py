from raydiff import *
def strperiod(mask,t):
 while t>1 and mask%(1<<(t//2))==mask>>(t//2):t//=2;mask%=(1<<t)
 return format(mask,'0'+str(t)+'b')[::-1]
def rays(n):
 R={};nseen=set()
 for x in range(1<<n):
  if x in nseen:continue
  y=x;L=[];M=[];a=u=0
  while 1:
   nseen.add(y)
   a=a*2+y%2;u=u*2+int(y%4>0);L.append(y)
   y=H(y)
   if y==x:break
  for y in L[::-1]:
   R[y]=(strperiod(a,len(L)),strperiod(u,len(L)))
   a=(a>>1)|((a&1)<<(len(L)-1))
   u=(u>>1)|((u&1)<<(len(L)-1))
 return R
if __name__=='__main__':
 from collections import defaultdict,Counter
 R=rays(13);S=defaultdict(set)
 for x,(a,u)in R.items():S[u].add(a)
 print(len(R),len(set(R.values())),len(S),Counter([len(v)for v in S.values()]))
 print('periods',Counter([len(k)for k in S]))
 for u,A in S.items():
  if len(A)>1:
   print(u,A)
   if len(u)>10:break
