from ptwrite import *
from itertools import combinations
Y=[adv(x,640,R+S) for x in X]
def endings(y,L=6,label=117,count=100000):
 p=subprocess.run(['./ptmerge',str(L),str(count),str(label)]+[str(z%2**64)for z in y],capture_output=True,text=True)
 opts=[tuple(map(int,l.split()))for l in p.stdout.splitlines()]
 for _,__,*qs in opts:
  zs=y
  for q in qs:zs=[ev(z<<19|q,13)for z in zs]
  if any(z%2**20!=975945 for z in zs):continue
  yield qs,zs
def loop(w=225):
 print('after',[(i,z%2**20)for i,z,_ in Y],flush=True)
 y=[z for h,z,_ in Y]
 seen=Counter()
 for j,(qs,zs) in enumerate(endings(y)):
  v=[settle(z,w)for z in zs]
  key=tuple(tag(z,640)for z in v)
  seen[key]+=1
  if min(key)>=0 and len(set(key))==4 and seen[key]==1:
   print('success',j,key,qs,flush=True)
   if key==tuple(range(4)):break
  if j%250==249:print('status',j,len(seen),seen.most_common(3),flush=True)
  if j==4000:break
 return seen
if __name__=='__main__':loop()
