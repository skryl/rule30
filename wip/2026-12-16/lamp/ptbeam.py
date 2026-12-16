from ptwheel import *
import itertools
def edge(a,b,width):
 x,y=a<<19,b<<19
 k=first(x^y)
 for u in range(width//2):
  k=first(x^y)
  if k!=-1 and k<=19:
   return u,k
  if k==-1 or k+2*u>=width+19:return None
  x=ev(x,1);y=ev(y,1)
def steer(a,t,k,q):
 while k>0:
  i=k-1
  if ev((a<<19)|q,t)>>i&1:q^=1<<i
  k-=2;t+=1
 return q
def choose(a,b,width,rng,limit=100,verbose=False):
 u,k=edge(a,b,width)
 if verbose:print("projected",u,k)
 seen=set()
 for trial in range(limit):
  q=steer(a,u,k,rng.randrange(1<<19))
  if q in seen:continue
  seen.add(q)
  if q not in safe:continue
  x,y=ev(a<<19|q,13),ev(b<<19|q,13)
  if first(x^y)<0:continue
  return q,x,y
def beam(a,b,width,seed=0,verbose=False):
 rng=random.Random(seed)
 qs=[]
 while len(qs)<100 and first(a^b)>6:
  r=choose(a,b,width,rng)
  if not r:
   if verbose:print("FAIL",len(qs),first(a^b),edge(a,b,width))
   return a,b,width,qs
  q,a,b=r;width-=7
  a&=(1<<width)-1;b&=(1<<width)-1
  qs.append(q)
  if verbose:print(len(qs),q,first(a^b),width)
 return a,b,width,qs
if __name__=='__main__':
 x=list(orbit())
 a,b=x[0],x[5];print('first',edge(a,b,1100))
 for seed in range(6):
  y,z,w,qs=beam(a,b,1100,seed,seed==0)
  print(seed,len(qs),first(y^z),w)

