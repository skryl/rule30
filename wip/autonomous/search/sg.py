from sv import *
from itertools import product
from collections import deque
def apply(X,op):
 parts=segments(op)
 return [execute(parts,x%(1<<330))%(1<<330)for x in X]
def state(X):
 return tuple(sorted(set((tag(y)if tag(y)!=None else -1) for y in (preload(x,6)for x in X))))
def search(N=120,mode='pair',L=8):
 Q=deque([('',randoms(0,N,mode),randoms(1,N,mode))]);seen=set();best=9999;Y=[]
 while Q:
  s,R,S=Q.popleft()
  a,b=state(R),state(S)
  if (a,b)in seen:continue
  seen.add((a,b))
  if len(a)==len(b)==1 and a[0]!=-1 and b[0]!=-1 and a[0]%4==b[0]%4:
   for k in range(8):
    u=rotate(a[0],k);v=rotate(b[0],k)
    if u%4!=2 or (u==2)==(v==2):continue
    t=duration(s)+30*(k+6)
    Y.append((t,s,k+6,u,v))
    if t<best:
     print('best',mode,len(seen),t,s,k+6,u,v,flush=True);best=t
  if len(s)<L and duration(s)<best+100 and set(a).isdisjoint(b):
   for c in 'TSM':Q.append((s+c,apply(R,c),apply(S,c)))
 print('seen',len(seen),mode,'answers',sorted(Y)[:8],flush=True)
def duration(s):return sum(len(p)for h,p in segments(s))
if __name__=='__main__':
 for m in ('pair','raw'):search(48,m,12)
