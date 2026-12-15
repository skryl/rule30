from collections import deque,Counter
from functools import lru_cache
import sys,time
from math import log2
class Model:
 def __init__(self,k):
  self.k=k;self.S=1<<k;self.M=self.S-1
 @lru_cache(None)
 def next(self,A,l,r):
  M=self.M;S=self.S
  Y=set(((((x<<2)|l|(r<<1))^((x<<1)|r|x))&M) for x in A)
  v=next(iter(Y));diff=0
  for y in Y:diff|=y^v
  b=(diff&-diff).bit_length()-1 if diff else self.k
  if not b:C=[(l1,r1)for l1 in range(2)for r1 in range(2)]
  elif b==1:C=[(l1,v&1)for l1 in range(2)]
  else:C=[(v>>(b-2)&1,v>>(b-1)&1)]
  B=frozenset((x>>b)|(z<<(self.k-b)) for x in Y for z in range(1<<b))
  return [(B,f,g)for f,g in C],b
 def search(self,T,lim):
  V={(frozenset(range(self.S)),i,j):0 for i in range(2) for j in range(2)}
  for t in range(T):
   P={}
   for (a,l,r),n in V.items():
    C,b=self.next(a,l,r)
    for y in C:P[y]=max(P.get(y,-2),n+b)
   V=P
   if t<20 or t%10==9:print('tick',t+1,'states',len(V),'max',max(V.values()),'mean',round(max(V.values())/(t+1),3),flush=True)
   if len(V)>lim:return
if __name__=='__main__':Model(int(sys.argv[1])).search(150,10000)
