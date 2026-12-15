from fire import *
from collections import Counter
class Open:
 def __init__(self,p,w):
  self.p=p;self.w=w
  h=self.h=prep(hot(5))
  self.Y=range(1<<w)
  self.mask=len(self.Y)-1
  self.add=[]
  for t in range(11):
   q=self.bkg(t)
   rel={}
   b=self.seed(t)
   for j in range(w):
    a=h.ps[(q+j)%143]
    if a<0:continue
    z=h.ss[a];n=min(w-j,5)
    for u in range(1<<n):
     if all(i in z for i in range(u,32,1<<n)):
      v=((u<<j)|(b&((1<<j)-1)))
      for k in range(v,1<<w,1<<(j+n)):
       rel[k]=(j,a)
   self.add.append(rel)
 def bkg(self,t):return (self.p+39*t)%143
 def seed(self,t):return cut(self.h.y,self.bkg(t),143)&self.mask
 def go(self,t,x):
  b=self.bkg(t);c=self.h.bit(b-1)
  if c==0 and x&1!=self.h.bit(b):return ()
  m=self.mask
  r=((x<<1|c)^(x|x>>1))&m
  u=r^(~x&(1<<(self.w-1)))
  return (r,u) if u!=r else (r,)
 def reach(self):
  cur=[set(self.Y) for _ in range(11)];r=0
  while True:
   n=0
   for t in reversed(range(11)):
    c=cur[t];d=cur[(t+1)%11];rel=set(self.add[t])
    s=rel.copy()
    for x in c-rel:
     nx=self.go(t,x)
     if nx and all(y in d for y in nx):s.add(x)
    n+=len(c)-len(s);cur[t]=s
   r+=1
   if n==0:break
  self.states=cur
  return r
 def split(self):
  s=self.states
  # classify as permanently quiet, forced hit or live under abstraction
  a=[set(self.add[t]) for t in range(11)]
  b=[set(self.add[t]) for t in range(11)]
  for j in range(10000):
   n=0
   for t in reversed(range(11)):
    q=(t+1)%11
    for x in s[t]-b[t]:
     y=self.go(t,x)
     if x not in a[t] and any(z in a[q] for z in y):a[t].add(x);n+=1
     if all(z in b[q] for z in y):b[t].add(x);n+=1
   if not n:break
  self.may=a;self.must=b
  self.hold=[z-y for z,y in zip(a,b)]
  self.rest=[z-y for z,y in zip(s,a)]
  return j
 def short(self,t,S):
  ans=[]
  for i in range(1,self.w+1):
   for x in range(1<<i):
    if all(k in S[t] for k in range(x,1<<self.w,1<<i)):
     ans.append((x,i))
   if ans:break
  return ans
def search(w):
 for p in range(13):
  o=Open(p,w)
  r=o.reach();k=o.split()
  print('w',w,'p',p,'S=%d'%sum(map(len,o.states)), 'safe=%d'%sum(map(len,o.rest)),'live=%d'%sum(map(len,o.hold)),'must=%d'%sum(map(len,o.must)),'r',r,k,'examples',o.short(0,o.hold)[:4],flush=True)
if __name__=='__main__':
 import sys
 for w in map(int,sys.argv[1:]):search(w)
