from altdyn import *
from collections import Counter

def count(u,N):
 r=[u]
 A=[]
 for k in range(N):
  if not r:break
  r=[z for R in r for z in paired(R)]
  A.append(len(r)//2)
 return tuple(A)
for n in range(6,17):
 S=reps(n)
 S={lift(u,0) for u in S if tap(u) and tap(lift(u,0))}
 R=Counter(count(u,6) for u in S)
 print(n,len(S),len(R),R.most_common(12),flush=True)
