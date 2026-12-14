from qhidden import *
from watch_duet import WORDS as W
def paths(x,n,c):
 for j in range(n):
  b=(c>>j)&1
  if b==0 and x&1:return
  x=tick(b,x)
  yield x
def check(F,cap=8):
 n,c=F
 C=[]
 for i,v in enumerate(W):
  m,X=vf(tuple(c>>j&1 for j in range(n)),(42,(v,)),cap)
  if m<2:return False
  y={x%4 for x in X}
  if len(y)!=1:return False
  C.append(next(iter(y)))
 return tuple(C)
def search():
 V=set();Z=defaultdict(set)
 for line in open('qhival_47.log'):
  a,b,n,c,*_=map(int,line.split())
  for j,vs in enumerate(zip(*(paths(x,n,c)for x in W)),1):
   p=tuple(x&3 for x in vs)
   if len(set(p))<3:continue
   Z[p].add((j,c%(1<<j)))
 from itertools import islice
 print(len(Z),len([p for p in Z if len(set(p))==4]),sum(len(v)for v in Z.values()),flush=True)
 for p in sorted(Z,key=lambda p:-len(set(p))):
  for F in sorted(Z[p]):
   v=check(F,16)
   if v:
    print(p,F,v,flush=True)
    break
if __name__=='__main__':
 from collections import defaultdict
 search()
