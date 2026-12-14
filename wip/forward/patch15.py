from kit15 import *
from functools import lru_cache
@lru_cache(None)
def ends(w):
 v=set(split(q,w)[0]for q in S)
 return ''.join(map(str,next(iter(v))))if len(v)==1 else None
def check(y,n=2):
 for j in itertools.combinations(range(len(y)),n):
  hs={}
  for z in itertools.product('01',repeat=n):
   p=list(y)
   for i,b in zip(j,z):p[i]=b
   p=''.join(p)
   h=ends(p)
   if h not in C or h in hs:break
   hs[h]=p
  else:yield j,hs
for w in W:
 for q in C:
  y=val(w,q)[2]
  print(w,q,y,list(check(y,2))[:2],flush=True)
