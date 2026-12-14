from collections import deque
from functools import lru_cache
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 13
limit=int(sys.argv[2]) if len(sys.argv)>2 else 25
mask=(1<<n)-1
def start():
 return (frozenset([j|z<<4 for j in (3,5,13) for z in range(1<<(n-4))]),frozenset([4521|z<<13 for z in range(1<<(n-13))]))
@lru_cache(None)
def one(x):
 z=((x<<1)^(x|x>>1))&mask
 if x>>(n-1):return (z,)
 return (z,z^(1<<(n-1)))
def step(S,c):
 return frozenset(y^c for x in S for y in one(x))
def low(S,i=1):return {x&((1<<i)-1) for x in S}
def search():
 q=deque([(start(),'',0)])
 seen=set()
 counts={}
 while q:
  state,s,r=q.popleft()
  if state in seen:continue
  seen.add(state);counts[len(s)]=counts.get(len(s),0)+1
  if len(seen)%1000==0:print('queued',len(seen),len(q),len(s),flush=True)
  x,y=state
  a,b=low(x),low(y)
  if a=={0} and b=={1} or a=={1} and b=={0}:
   if a=={1}: x,y=y,x
   A=low(x,3);B=low(y,3)
   if len(low(x,2))==2 and B=={1,5}:
    print('found',s,r,'normal',a=={0},A,B,len(x),len(y),flush=True)
   elif len(low(x,2))==len(low(y,2))==2:
    print('open',s,r,'normal',a=={0},A,B,len(x),len(y),flush=True)
  if len(s)>=limit:continue
  if len(a|b)==1:
   z=list(a)[0]
   q.append(((step(state[0],0),step(state[1],0)),s+'0',r+(z<<len(s))))
  q.append(((step(state[0],1),step(state[1],1)),s+'1',r))
 print('done',counts)
search()
