from watch_head_sentry import *
from collections import Counter
import random as r
S=list(frontier(True))[-1]
def relaxed(maxn=100,width=36,lim=500000):
 s=S
 for t in range(20,maxn):
  p=[x for x in s if (x % (1<<28)==CORE and x>>28&15 in VALID)]
  c=958 >> (t%10)&1
  if t%10==0:print(t,len(s),len(p), len({x%(1<<28) for x in s}), Counter(hex(x%(1<<28)) for x in s).most_common(2))
  if p and t%10==0:print('first',p[:10]);return
  if len(s)>lim:print('exceeded',t,len(s));return
  s={tick(x|(b<<width),c)%(1<<width) for x in s if c or not x&1 for b in (0,1)}
def sample(y,tmax=500):
 x=(y<<28)|CORE
 for t in range(tmax):
  if t>=20 and t%10==0:
   if x%(1<<28)==CORE and (x>>28)&15 in VALID:return 'restored',t,hex(x>>28&255)
   if x%8192 in STABLE:return 'stable',t
  c=958>>(t%10)&1
  if not c and x&1:return 'alarm',t
  x=tick(x,c)
 return 'exceeded',
if __name__=='__main__':
 relaxed()
 for a in (0x59,0xd9,0x39):
  cs=Counter(sample(a+(r.getrandbits(240)<<8)) for _ in range(10000));print(a,cs.most_common(8),'restored',[(p,n) for p,n in cs.items() if p[0]=='restored'][:4],sum(n for p,n in cs.items() if p[0]=='restored'))
