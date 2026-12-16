from txverify import best
from recurrent import _evolve
from collections import Counter
from glob import glob
def test(line,i,flip=False):
 j,p,b,m,a,x,q,r,s,v,w,*_=map(int,line.split())
 start,target,other=(a,v,w)if i==0 else(x,w,v)
 n=j+9
 z=(start<<19)|q
 lamp=_evolve(z,8)>>(11+j)&1
 assert lamp==int([p,b][i]==4)
 trace=[]
 if flip:
  k,t=best(z,n+19,8)
  z=_evolve(z,8)^(1<<(11+j))
  c,u=best(z,k,5)
  trace.append((k,t,c,u));z=_evolve(z,5)
 else:
  c,u=best(z,n+19)
  trace.append((0,'',c,u));z=_evolve(z,13)
 for command in r,s:
  y=command|z<<19
  c,u=best(y,c+19)
  z=_evolve(y,13)
  trace.append((0,'',c,u))
 o=z%(1<<n)
 if not flip:assert o==target and c>=n
 return o,c,trace,int(c>=n and o==other),int(c>=n and o==target)
def both(line):return [test(line,i,True)[3:]for i in (0,1)]
if __name__=='__main__':
 for path in sorted(glob("ph-[0-4]-[0-4]-0.log")):
  print(path,Counter(tuple(both(l))for l in open(path)))
