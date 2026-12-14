exec(open('choose/reach.py').read().split("if __name__")[0])
exec(open('choose/search.py').read().replace('n=int(sys.argv[1]) if len(sys.argv)>1 else 13','n=13').split('def search():')[0])
from itertools import product
def distribute(spec):
 mode,t,c,r,inv=cv(spec)
 S=start()
 for i in range(t):
  z=(c>>i)&1
  S=tuple(step(W,z)for W in S)
 if inv: S=S[::-1]
 return tuple(frozenset(v for v in S[u]if v>>(u+1)&1==b) for u,b in product(range(2),repeat=2))
def merge(S):
 q=deque([(S,0,0,0)])
 seen=set()
 while q:
  S,t,c,r=q.popleft()
  if S in seen:continue
  seen.add(S)
  heads=tuple(low(s)for s in S)
  if all(len(j)==1 for j in heads) and heads[0]!=heads[1] and heads[2]!=heads[3]:
   return t,c,r,heads
  if t>=20 or len(seen)>2000:continue
  if S[0]&S[1] or S[2]&S[3]:continue
  allbits=set().union(*heads)
  if len(allbits)==1:
   z=next(iter(allbits))
   q.append((tuple(step(s,0)for s in S),t+1,c,r+z*(1<<t)))
  q.append((tuple(step(s,1)for s in S),t+1,c+(1<<t),r))
def search(path):
 for s in open(path):
  if lit(s)[0]==0:continue
  S=distribute(s)
  ans=merge(S)
  if ans:print(s.strip(),ans,lit(s),flush=True)
search(sys.argv[1])
