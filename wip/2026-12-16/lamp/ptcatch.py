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
 while len(qs)<42 and first(a^b)>11:
  r=choose(a,b,width,rng)
  if not r:
   if verbose:print("FAIL",len(qs),first(a^b),edge(a,b,width))
   return a,b,width,qs
  q,a,b=r;width-=7
  a&=(1<<width)-1;b&=(1<<width)-1
  qs.append(q)
  if verbose:print(len(qs),q,first(a^b),width)
 return a,b,width,qs
from drum_mirror_stream import strip
from orbits import sample
from rule30 import Row

def fixed(x,w,rounds=20):
 k,z,c=force(x,w,rounds)
 return k>=w and (x^z)&((1<<w)-1)==0

def find():
 xs=list(orbit())
 for w in range(528,790):
  if all(fixed(xs[i],w)for i in [1,6,11,16]):break
 print('width',w)
 for seed in range(20):
  a,b,k,qs=beam(xs[6],xs[1],1100,seed)
  if len(qs)!=42:continue
  s=strip(tuple(qs))[-787:]
  rows=[]
  for i in [6,1,16,11]:
   z=int(s[::-1],2)|(xs[i]&((1<<306)-1))<<787
   u=ev(z,153);v=ev(z,546)
   rows.append((u>>786&1,v&1))
  if rows!=[(0,0),(1,1),(0,0),(1,1)]:continue
  print('seed',seed,'b',rows,'q',qs)
  print("west",hex(int(s[::-1],2)))
  for i in [6,1,16,11]:
   row=Row(s+format(xs[i],"01100b")[::-1],-799)
   windows=[(153,-646,787),(546,-253,1)]
   name,(w0,y)=sample(row,windows)
   print(i,name,int(w0[-1]),int(y),hex(xs[i]&((1<<w)-1)))
   for d in (0,100,392):
    _,(y1,)=sample(row,windows[1:],flip=(153+d,140-d));assert int(y1)!=int(y)
  return seed,qs,s,w
if __name__=='__main__':find()

