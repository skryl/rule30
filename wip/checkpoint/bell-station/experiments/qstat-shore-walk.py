exec(open('qstat-shore-speed.py').read().rsplit('if __name__',1)[0])
from math import gcd
from functools import lru_cache
import sys
sys.setrecursionlimit(20000)
def left(w,k=6,show=True):
 T=len(w);D=sum(b for h,b in w)
 if not D<2*T:return
 @lru_cache(None)
 def at(u,j):
  if j<2:return w[u][0]>>(1-j)&1
  return at((u+1)%T,j-2+w[u][1])^(at(u,j-1)|at(u,j-2))
 if show:print('T',T,'D',D,'g',gcd(T,D))
 self=Model(k);a=frozenset(range(1<<k));sil=0
 for iter in range(6):
  for u,(h,b) in enumerate(w):
   C,c=self.next(a,h&1,h>>1)
   if c!=b:
    if show:print('wrong advance',u,b,'got',c)
    return
   y=min(a)
   V=(((y<<2)|h)^((y<<1)|(h>>1)|y))
   for j in range(c):
    p=V>>(c-j-1)&1;q=at((u+1)%T,j)
    if p!=q:
     if show:print('wrong left',u,c,j,p,q)
     return
   a=C[0][0]
 S={};row=0
 for j in range(15000):
  x=sum(at(u,j)<<u for u in range(T))
  row|=x<<(T*j)
  v=(row>>(T*max(0,j-1)))
  if j>=1 and v in S:
   i=S[v];n=j-i
   if show:print('cycle',i,n,'G',n*T//gcd(n,2*T-D),'W',hex(sum(at(0,i+z)<<(-z%n) for z in range(n)))[:60], 'head',hex(sum(at(0,z)<<z for z in range(i))))
   return i,n
  if j>=1:S[v]=j
 if show:print('large cycle')
if __name__=='__main__':
 left([(3,1),(1,0),(2,2),(1,0),(2,2),(1,0),(2,2),(1,0),(3,3),(2,1)],5)
 left([(2,1)]*8+[(3,3)],6)
