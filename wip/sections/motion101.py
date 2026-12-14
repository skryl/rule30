from states101 import *
from functools import lru_cache
from dataclasses import dataclass
from typing import NamedTuple
class S(NamedTuple):
 ph:int
 n:int
 w:int
 r:int=0
 q:frozenset=frozenset({0})
 def include(self,target,off=0):
  # target begins at +off
  if off<0 or off+target.n>self.n:return False
  if (self.w>>off)&((1<<target.n)-1)!=target.w:return False
  v=self.n-off-target.n
  if target.r<=v:return ((self.w>>(off+target.n))&((1<<target.r)-1))in target.q
  for a in self.q:
   u=(self.w>>(off+target.n))|(a<<v)
   for b in range(1<<max(0,target.r-v-self.r)):
    if ((u|(b<<(v+self.r)))&((1<<target.r)-1)) not in target.q:return False
  return True
 def next(self,B=16):
  u=self.w>>(self.n-2)
  r,q,delta=step(self.r,self.q,u,B)
  n=self.n-delta
  return S(self.ph+11,n,E(self.w|(next(iter(self.q))<<self.n))&((1<<n)-1),r,frozenset(q))
 def patch(self,L,x):
  return S(self.ph-L,L+self.n,((self.w<<L)|ground(self.ph-L,L))^x,self.r,self.q)
 def low(self,n):
  return S(self.ph+n,self.n-n,self.w>>n,self.r,self.q)
 def norm(self):
  y=self.w^ground(self.ph,self.n)
  if not y:return None
  u=low(y)
  return self.low(u)
def loadF(t=41*34):
 H=states101(N=t)
 z={}
 for v in H[-41:]:
  i,L,d,r,q,x,h=v
  s=S(phase(i,-L),L-d,(x>>(h-L))&((1<<(L-d))-1),r,frozenset(q))
  assert s.ph not in z
  delta=min(L-e[1] for e in H if e[0]<i)
  z[s.ph]=(s,delta>=2,i%41)
 return z
F=loadF()
R=[S(82,13,4521),S(82,4,3),S(82,4,5),S(82,4,13)]
def classify(s,span=256,B=16,early=False):
 u=2*span+64;v=s.patch(u,0);origin=v.ph
 for t in range(span+1):
  if v.n<4:break
  y=v.w^ground(v.ph,v.n)
  if y:
   d=low(y);p=(v.ph+d)%101
   if p in F and F[p][1] and v.include(F[p][0],d):return ('F',t,d-u,p)
   off=d-(p-82)%101
   if off>=0 and off+13>=d and (d-off<=11):
    for j,z in enumerate(R):
     if v.include(z,off):return ('R'+str(int(not j)),t,off-u,p)
   if v.n-d<3 and early:break
  v=v.next(B)
 return None
def single(cases=20):
 for ph,(f,valid,i)in F.items():
  if not valid:continue
  for l in range(1,cases+1):
   if (ph-l)%101 not in (4,26,94):continue
   alt=classify(f.patch(l,1),384,16,True)
   print('test',ph,l,(ph-l)%101,alt)
if __name__=='__main__':
 print('checks',[(ph,classify(f,60))for ph,(f,valid,i)in F.items() if valid][:5])
 single(102)
