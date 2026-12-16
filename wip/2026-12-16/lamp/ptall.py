from pttwin import low
from ptlampwalk import *
pairs=[(0,1),(2,3),(4,5),(6,7)]
extra=[(0,2),(4,6),(0,4)]
allPairs=list(itertools.combinations(range(8),2))
classes=[3,1,2,0,2,0,3,1]
need=[(i,j)for i,j in allPairs if classes[i]!=classes[j]]
def deltas(cs,edges):
 return [edge2(cs[i],cs[j])for i,j in edges]
def countd(xs,edges,n=650):
 return deltas([streams(x,n)for x in xs],edges)
def opts8(xs,n=600,cost=7,floor=50,limit=8,rng=None,edges=pairs):
 cs=[streams(x,n)for x in xs];mask=(1<<n)-1
 D=deltas(cs,edges)
 if max(D)>=2*n-22:return
 cap=[max(floor,x)for x in D]
 def gen(c,j,q):
  d=deltas(c,edges)
  if sum(max(0,v-lim+j-18)for v,lim in zip(d,cap))>cost:return
  if j<0:
   if q in safe:yield q,[x-26 for x in d]
   return
  states=[(low(((u|v)<<1)&mask,n),u) for u,v in c]
  for b in ([0,1]if not rng or rng.getrandbits(1)else [1,0]):
   s=states if not b else [(u^mask,v)for u,v in states]
   yield from gen(s,j-1,q|b<<j)
 yield from itertools.islice(gen(cs,18,0),limit)
def walk(seed=1,N=300,edges=pairs+extra):
 rng=random.Random(seed);xs=roles()
 D=countd(xs,edges);qs=[]
 for j in range(N):
  got=None
  for l in [8,12,16,22,28,36]:
   opts=list(opts8(xs,max(D)//2+34,cost=l,limit=5,rng=rng,edges=edges))
   if opts:
    got=min(opts,key=lambda o:(sum(max(25,v)for v in o[1]),max(o[1]),rng.random()));break
  if not got:print('fail',j,D);break
  q,D=got;qs.append(q);xs=move(xs,q)
  if min(D)<12 or j%8==0:D=countd(xs,edges,max(D)//2+48)
  if (j+1)%5==0 or j<5:
   print(j+1,l,D,'max',max(countd(xs,need,max(D)//2+68)),flush=True)
  if max(D)<60 or max(D)>1280:break
 return qs,xs
if __name__=='__main__':
 qs,xs=walk()
 print(len(qs),qs)
