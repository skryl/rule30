from math import gcd
from collections import Counter
import sys
sys.setrecursionlimit(500000)
def components(active,E):
 idx={};vis=set();stack=[];low={};allcomps=[]
 def visit(v):
  idx[v]=low[v]=len(idx)
  vis.add(v);stack.append(v)
  for w in E[v]&active:
   if w not in idx:visit(w);low[v]=min(low[v],low[w])
   elif w in vis:low[v]=min(low[v],idx[w])
  if low[v]==idx[v]:
   comp=set()
   while True:
    w=stack.pop()
    comp.add(w);vis.remove(w)
    if w==v:break
   allcomps.append(comp)
 for v in active:
  if v not in idx:visit(v)
 return allcomps
def per(comp,E):
 depth={};p=0
 def visit(v,k):
  nonlocal p
  if v in depth:p=gcd(p,k-depth[v]);return
  depth[v]=k
  for w in E[v]&comp:visit(w,k+1)
 visit(next(iter(comp)),0)
 return abs(p)
def report(active,E):
 c=Counter()
 for comp in components(active,E):
  p=per(comp,E)
  if not p or not any((x^y)&2 for x,y in comp):continue
  c[len(comp),p,sum(1 for x,y in comp if x%4==3 and y%4==1),sum(1 for x,y in comp if x%4==1 and y%4==3),min((x&2 for x,y in comp)),min((y&2 for x,y in comp))]+=1
 print('scc',c.most_common(10))
