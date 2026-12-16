from ptsecond import *
from functools import lru_cache
from collections import Counter
@lru_cache(64)
def intro(i=0):
 return tuple(adv(x,1750,R)[1]for x in X)
def streams(x,n=650):
 a=b=0
 for t in range(n):
  a|=(x&1)<<t;b|=(x&2)<<t
  x^=(x>>1)|(x>>2)
 return a,b>>1
def low(v,n=510):
 y=v
 for i in range(1,n.bit_length()+1):
  y^=y<<(1<<(i-1))
 return y%2**n
def edge2(C,D):
 u,v=C;x,y=D
 a=first(u^x)
 b=first((u|v)^(x|y))
 return min([2*a if a>=0 else 1<<12,2*b+1 if b>=0 else 1<<12])
def exact(xs,n=650,slack=0,debug=0):
 cs=list(map(lambda x:streams(x,n),xs))
 D=[edge2(cs[2*i],cs[2*i+1])for i in [0,1]]
 if debug:print('D',D)
 if max(D)>2*n-22:return
 mask=(1<<n)-1
 def gen(c0,c1,j,q):
  if j<0:
   if q in safe:yield q
   return
  need=[None,None];states=[]
  for i,(u,v) in enumerate([c0,c1]):
   d=D[i]
   z=low(((u|v)<<1)&mask,n)
   if ((d+j+18)&1)==0:need[i]=z>>((d-j+18)//2)&1
   states.append((z,u))
  if need[0]!=None and need[1]!=None and need[0]!=need[1]:return
  for b in [0,1]:
   if (need[0]!=None and b!=need[0]) or (need[1]!=None and b!=need[1]): continue
   a0,u0=states[0];a1,u1=states[1]
   flip=mask if b else 0
   yield from gen((a0^flip,u0),(a1^flip,u1),j-1,q|b<<j)
 yield from gen(cs[0],cs[2],18,0)
def dist(xs,n=2000):
 return [2*a+b-19 if a>=0 else 4096 for a,b in (edge(xs[i],xs[i+1],n)or(-1,None)for i in [0,2])]
def move(xs,q):return tuple(ev(x<<19|q,13)for x in xs)
def test(k=0):
 ys=intro()
 D=dist(ys);qs=list(exact(ys,620,debug=True))
 print('start',D,'exact',len(qs),qs[:8])
 for q in qs[:3]:print('q',q,dist(move(ys,q)))
 return ys,qs
if __name__=='__main__':
 ys,qs=test()
 rng=random.Random(123)
 for n in range(5):
  q=rng.choice(list(safe));ys=move(ys,q)
  E=list(exact(ys,620))
  print(n,dist(ys),len(E),dist(move(ys,E[0]))if E else None)
def options(xs,n=580,cost=3,a0=100,a1=100,limit=24,rng=None):
 cs=[streams(x,n)for x in xs];mask=(1<<n)-1
 D=[edge2(cs[i],cs[i+1]) for i in (0,2)]
 if max(D)>=2*n-22:return
 def gen(c,j,q):
  d=[edge2(c[i],c[i+1])+j-18 for i in (0,2)]
  pen=[x-y for x,y in zip(d,D)]
  if pen[0]>a0 or pen[1]>a1 or sum(pen)>cost:return
  if j<0:
   if q in safe:yield (q,(d[0]-7,d[1]-7))
   return
  states=[(low(((u|v)<<1)&mask,n),u) for u,v in c]
  for b in ([0,1]if not rng or rng.getrandbits(1)else [1,0]):
   s=states if not b else [(u^mask,v)for u,v in states]
   yield from gen(s,j-1,q|b<<j)
 yield from itertools.islice(gen(cs,18,0),limit)

def walk(seed=1,k=150):
 rng=random.Random(seed)
 xs=intro();D=dist(xs);qs=[]
 for j in range(k):
  if min(D)<21:return D,qs,xs
  got=None
  for l in [0,1,2,4,6,8,11,14]:
   opts=list(options(xs,max(D)//2+27,cost=l,limit=7,rng=rng))
   if opts:
    got=min(opts,key=lambda e:(max(e[1]),sum(e[1]),rng.random()))
    break
  if not got:
   print('NO',j,D);return D,qs,xs
  q,new=got;qs.append(q);xs=move(xs,q)
  if j<5 or j%10==0:
   print(j,D,q,new,dist(xs),len(opts),flush=True)
  D=new
 return D,qs,xs
