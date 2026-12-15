from open import *
from random import Random
def groups(p,w):
 o=Open(p,w);o.reach();o.split()
 for t in range(11):
  print('t=',t,'ph=',o.bkg(t),'seed=',o.seed(t),'live',sorted(o.hold[t]))
  g=lambda i,x: ('emit' if x in o.add[i] else 'forced' if x in o.must[i] else 'guard' if x in o.rest[i] else 'wait')
  for x in sorted(o.hold[t]):
   nxt=o.go(t,x)
   print('  ',x,[(y,g((t+1)%11,y)) for y in nxt])
 print('release',[[o.add[t] for t in range(11) if o.add[t]]][0])
def delays(p,w,T,N):
 o=Open(p,w);o.reach();o.split()
 rng=Random(811)
 for a in sorted(o.hold[0]):
  stats=[]
  for n in range(N):
   x=a|(rng.randrange(1<<64)<<w)
   for t in range(T):
    b=x&o.mask
    if b in o.add[t%11]:break
    c=o.h.bit(o.bkg(t)-1)
    x=(x<<1|c)^(x|x>>1)
   stats.append(t)
  print(a,min(stats),max(stats),sum(stats)//N, Counter(stats).most_common(6))
if __name__=='__main__':
 import sys
 p,w=map(int,sys.argv[1:])
 groups(p,w);delays(p,w,6000,1000)
