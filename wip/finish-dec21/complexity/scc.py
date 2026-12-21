from ray import *
def SCC(p,nsteps,limit):
 vs = valid(min(p,12))
 def can(a):
  m=min(12,p)
  s=a+a[:m-1]
  x=sum(int(c)<<(2*j) for j,c in enumerate(s[:m]))
  for i in range(m,len(s)):
   x=(x>>2)|(int(s[i])<<(2*m-2))
   if x not in vs:return False
  return True
 nodes=set()
 for z in vs:
  s=''.join(str((z>>(2*i))&3) for i in range(min(p,12)))
  if can(s):nodes.add(line(s))
 ns=list(nodes)
 print('test',p,len(ns))
 fs={}
 for v in ns:
  if len(ns)>limit:break
  f=[]
  for b in (0,1):
   u=bit(v,b)
   if u[0]>nsteps*p:continue
   if u not in nodes:ns.append(u);nodes.add(u)
   f.append(u)
  fs[v]=f
 print('visited',len(ns))
 from collections import defaultdict
 back=defaultdict(list)
 for k,f in fs.items():
  for u in f: back[u].append(k)
 def reach(x,edges):
  reached={x};todo=[x]
  for y in todo:
   for z in edges.get(y,[]):
    if z not in reached:
     reached.add(z);todo.append(z)
  return reached
 done=set()
 for x in ns:
  if x[0]!=p:break
  if x in done:continue
  prev=reach(x,back)
  big=[v for v in prev if v[0]>p]
  if not big:continue
  via=reach(x,fs)
  comp=prev&via
  done.update(comp)
  if any(a[0]>p for a in comp):print('HIT',p,fmt(x),Counter(a[0] for a in comp),next(fmt(a) for a in comp if a[0]>p))
if __name__=='__main__':
 for p in range(1,12):SCC(p,6,250000)
