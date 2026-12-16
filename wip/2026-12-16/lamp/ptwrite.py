from ptmerge import *
def rows(n=15,s=0,L=6,label=8731,count=100000):
 y=pres(n,s)
 p=subprocess.run(['./ptmerge',str(L),str(count),str(label)]+[str(z%2**64)for z in y],capture_output=True,text=True)
 opts=sorted(tuple(map(int,l.split()))for l in p.stdout.splitlines())
 for _,__,*qs in opts:
  zs=y
  for q in qs:zs=[ev(z<<19|q,13)for z in zs]
  assert all(z%2**20==975945 for z in zs)
  yield qs,zs
def process(n=15,s=0,L=6,wait=165):
 cols={}
 for j,(qs,zs) in enumerate(rows(n,s,L)):
  key=tuple(tag(settle(z,wait),640)for z in zs)
  if min(key)>=0 and len(set(key))==4 and key not in cols:
   cols[key]=qs;print(j,key,qs,flush=True)
   if (1,0,3,2)in cols and (1,3,0,2)in cols:break
  if j==1800:break
 return cols
if __name__=='__main__':
 process()
