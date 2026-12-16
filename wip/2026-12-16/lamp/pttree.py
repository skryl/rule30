from pttwin import *
from ptrotate import inspect
def ranks(cs):
 a,b,c,d=cs
 return sorted((edge2(a,b),max(edge2(a,c),edge2(b,c)),max(edge2(a,d),edge2(b,d),edge2(c,d))))
def rd(xs,n=550):
 return ranks([streams(x,n)for x in xs])
def options3(xs,n=580,cost=5,floor=45,limit=10,rng=None):
 cs=[streams(x,n)for x in xs];mask=(1<<n)-1
 D=ranks(cs)
 if max(D)>=2*n-22:return
 cap=[max(floor,x)for x in D]
 def gen(c,j,q):
  r=ranks(c)
  pen=sum(max(0,r[i]-cap[i]+j-18)for i in range(3))
  if pen>cost:return
  if j<0:
   if q in safe:yield q,[d-26 for d in r]
   return
  states=[(low(((u|v)<<1)&mask,n),u) for u,v in c]
  for b in ([0,1]if not rng or rng.getrandbits(1)else [1,0]):
   s=states if not b else [(u^mask,v)for u,v in states]
   yield from gen(s,j-1,q|b<<j)
 yield from itertools.islice(gen(cs,18,0),limit)

def tree(seed=0,maxsteps=220,target=50):
 xs=intro();D=rd(xs);qs=[];rng=random.Random(seed)
 for j in range(maxsteps):
  got=None
  for c in (2,4,6,9,12,15,18,22,26):
   opts=list(options3(xs,max(D)//2+35,cost=c,limit=9,rng=rng))
   if opts:
    got=min(opts,key=lambda pair:(sum(max(26,d)for d in pair[1]),pair[1][-1],rng.random()));break
  if not got:
   print('fail',j,D,flush=True);return
  q,new=got
  xs=move(xs,q);qs.append(q)
  if new[0]<9 or j%8==0 or max(new)<65:
   new=rd(xs,max(D)//2+35)
  D=new
  if not j%10 or max(D)<70:
   print(seed,j+1,c,D,[first(xs[i]^xs[k])for i,k in itertools.combinations(range(4),2)],flush=True)
  if max(D)<=target and len(qs)%3==0:break
 return qs,xs
if __name__=='__main__':
 import json
 for seed in [1,2,3]:
  out=tree(seed)
  if out:
   qs,ys=out;k=len(qs);json.dump(qs,open('pttree%d.json'%seed,'w'))
   inspect(k,200,225,qs)
