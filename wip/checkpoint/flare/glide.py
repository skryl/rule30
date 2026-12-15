from frontgraph import *
from collections import Counter
from functools import cache
from itertools import product
class Cycle:
 def __init__(self,L,v,y,p,T,j=0,w=10,hot=()):
  self.L=L;self.v=v;self.y=y;self.p=p;self.T=T;self.j=j;self.w=w;self.hot=hot
  self.bit=lambda i:y>>(i%L)&1
  self.pos=lambda t:p+t*v+(t*j//T)
 def allowed(self,n,w):return True
 def lift(self,q,t,w=None):
  if w is None:w=self.w
  mask=(1<<w)-1
  phi=self.pos(t)
  h,c,a=map(self.bit,[phi-2,phi-1,phi])
  d=self.pos(t+1)-self.v-phi
  assert d in (-1,0)
  z=set()
  if d==-1:
   for i in range(mask+1):
    l=((i<<2|c<<1|h)^(i|(i<<1|c)))&mask
    if l in q:z.add(i)
  else:
   for i in range(mask+1):
    if c==0 and i&1!=a:continue
    l=((i<<1|c)^(i|i>>1))&mask
    k=l^(~i&(1<<(w-1)))
    if l in q and k in q:z.add(i)
  if t==0 and self.hot:
   b,m=self.hot
   z={i for i in z if (i^b)&((1<<m)-1)==0}
  return z
 def fixed(self):
  q=set(range(1<<self.w));r=0
  while True:
   r+=1;old=q
   for t in reversed(range(self.T)):
    q=self.lift(q,t)
   if old==q:return q
 def branches(self,q=None):
  if q is None:q=self.fixed()
  yield self.T,q
  for t in reversed(range(self.T)):
   q=self.lift(q,t)
   yield t,q
def hot(w=8):
 L=143
 y,v=get(L)
 p=9;b=(y>>9&1)|2
 return Cycle(L,v,y,p,26,-13,w,(b,2))
def cold(w=9,p=18):
 L=143;y,v=get(L)
 return Cycle(L,v,y,p,11,0,w)
if __name__=='__main__':
 for w in range(3,14):
  c=hot(w);q=c.fixed();print(w,len(q),sorted(q)[:4])
  if q:
   for t,s in c.branches(q):print(t,c.pos(t)%143,len(s),[hex(x)for x in sorted(s)[:3]])
   break
