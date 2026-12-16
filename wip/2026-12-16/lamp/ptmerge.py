from ptfifo import *
from drum_pitch_carry import seed
import subprocess
def firstreg(q,b,s=0):
 return seed(q,b)|(s<<20)
def pres(n=15,s=0):
 return [settle(firstreg(i//2,i%2,s),n)for i in range(4)]
def tests(n,s=0,L=6,label=8731,count=100000):
 y=pres(n,s)
 p=subprocess.run(['./ptmerge',str(L),str(count),str(label)]+[str(z%2**64)for z in y],capture_output=True,text=True)
 opts=sorted(tuple(map(int,l.split()))for l in p.stdout.splitlines())
 print('stats',p.stderr.strip(),'outputs',len(opts),'few',opts[:3],flush=True)
 m=Counter()
 for _,__,*qs in opts:
  zs=y
  for q in qs:zs=[ev(z<<19|q,13)for z in zs]
  if any(z%2**20!=975945 for z in zs):raise ValueError()
  key=tuple(tag(settle(z,165))for z in zs)
  m[-1 if min(key)<0 else len(set(key))]+=1
  if len(set(key))==4 and -1 not in key:
   print('PASS',n,L,label,*qs,'map',key,flush=True)
   return qs,key
 print('failed',m,flush=True)
if __name__=='__main__':
 for n in [15,30,45,60]:
  if tests(n):break
