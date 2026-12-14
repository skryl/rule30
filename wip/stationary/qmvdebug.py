from qmulti_validate import *
n,c,q,m,x=next(data('qmultir.log'))
def debug(n,c,q,m,x,W):
 M=(1<<W)-1;H=1<<(W-1)
 U=[{a&M}for a in x]
 for j in range(100):
  Z=U
  for t in range(n):
   a=(c>>t)&1;b=(q>>t)&1
   Y=[]
   for S in Z:
    if not a and any(x&1!=b for x in S):print('bad',j,t,len(S));return
    V=set()
    for x in S:
     y=((2*x+a)^(x|x>>1))&M;V.add(y)
     if not x&H:V.add(y^H)
    Y.append(V)
   Z=Y
   if sum(map(len,Y))>100000:print('full',j,t);return
  Z=Z[-1:]+Z[:-1]
  V=[S|Y for S,Y in zip(U,Z)]
  if len(set.union(*V))<sum(map(len,V)):print('merge',j);return
  if V==U:print('good',list(map(len,V)));return
  U=V
for W in range(10,25,2):print(W,end=' ');debug(n,c,q,m,x,W)
