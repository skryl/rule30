from retlift import *
def tap(u):return ((u[1]^u[2]).bit_count()&1)==1
def paired(u):
 if not tap(u):return []
 v=lift(u,0)
 if tap(v):return []
 return [z for d in range(2) if tap(z:=lift(v,d))]
def scan(u,L):
 n=1
 for j in range(L):
  q=paired(u)
  yield len(q)
  if not q:break
  u=q[0]
if __name__=='__main__':
 from collections import Counter
 for n in range(7,17):
  S=reps(n)
  print(n,len(S),Counter(tuple(scan(u,4)) for u in S if tap(u)),flush=True)
