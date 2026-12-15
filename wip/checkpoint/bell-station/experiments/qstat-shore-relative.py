exec(open('qstat-bbell-guardwall.py').read().rsplit('if __name__',1)[0])
from math import gcd
from collections import Counter
import sys
sys.setrecursionlimit(200000)
def pattern(n,W,r,t,d):
 assert gcd(t,d)==1 and (r*t+d)%n==0
 inv=pow(d,-1,t)
 def at(k):
  y=(-inv*k)%t;i=(k+d*y)//t
  return W>>((i+r*y)%n)&1
 V=[at(i)for i in range(n)]
 return V
def path(z,t,d,lim=10000,maxlen=2000):
 w=(1<<(2*t))-1
 b=z
 visited={};parent={}
 def extend(u,x):
  v=(u<<1|x)&w
  return v
 def choices(u):
  A=(u>>(2*t-1))&1;B=(u>>(t+d-1))&1;C=(u>>(t-1))&1;D=(u>>(d-1))&1
  Z=A^B
  return [x for x in range(2)if C|x==Z and (not x or C^D==1)]
 R=[]
 child=choices(z>>1)
 if len(child)<2:return 0,0
 first=z^1
 A=[first];seen={first};depth=0
 while A and len(seen)<lim and depth<maxlen:
  depth+=1;B=[]
  for u in A:
   for x in choices(u):
    v=extend(u,x)
    if v not in seen:B.append(v);seen.add(v)
  A=B
 return depth,len(seen)
def info(n,W,r,t,d):
 if gcd(t,d)!=1 or (r*t+d)%n:return
 V=pattern(n,W,r,t,d)
 S=[]
 for j in range(n):
  b=sum(V[(j-i)%n]<<i for i in range(2*t+1))
  a,k=path(b,t,d)
  if a:S.append((a,k,j))
 print('n t d',n,t,d,'tries',len(S),'top',sorted(S,reverse=True)[:6],flush=True)
if __name__=='__main__':
 info(137,0x616731d99ced277392fc8e7f03e9c0c217,-25,11,1)
 for p,a,r in [(4,3,22),(3,3,13),(5,3,105),(9,45,26)]:
  n,W,_=ring(p,a)
  for t in range(2,100):
   d=(-r*t)%n
   if 0<d<t and gcd(t,d)==1:info(n,W,r,t,d)
