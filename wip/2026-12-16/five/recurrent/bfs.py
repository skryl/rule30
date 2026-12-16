from phase import *
from collections import deque
def advance(p,w):
 y=[]
 for r in w:
  y.extend(emit(p,r))
  if r==3:p=(p+1)%5
 return p,tuple(y)
def tick(v,r):
 w=(r,)
 p=[]
 for a in v:
  b,w=advance(a,w)
  p.append(b)
 return tuple(p),w
def search(q,a,cap=10,lim=200000):
 p=q[-1:]+q[:-1]
 start=p,(),()
 seen={start:''}
 todo=deque([start])
 while todo:
  x=todo.popleft()
  u,z,o=x
  for r in (o[:1] or range(5)):
   v,w=tick(u,r)
   k=z+(r,)
   t=o+w
   n=min(len(k),len(t))
   if k[:n]!=t[:n]:continue
   k=k[n:];t=t[n:]
   if len(k)+len(t)>cap:continue
   if v==q and not k and set(t)<=set(a):return seen[x]+str(r),t
   y=v,k,t
   if y in seen:continue
   if len(seen)>lim:return -len(seen)
   seen[y]=seen[x]+str(r)
   todo.append(y)
 return len(seen)
if __name__=='__main__':
 for a,q,r in paths():
  if len(set(q))==1 or len(a)<2:continue
  print(a,q,search(q,a,10,100000),flush=True)
