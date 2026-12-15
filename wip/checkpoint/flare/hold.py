from frontgraph import *
from random import Random
def stats(L,n,T,R):
 rng=Random(31); seen={}
 y,v=get(L)
 for ph in range(L):
  stable=[]
  for _ in range(R):
   z=rng.randrange(1<<40)
   tr=list(sim(L,ph,z,T))
   if tr[-1][1]>-10:
    stable.append(tr)
    k=tuple(x[2] for x in tr[-n:])
    a=min(k[i:]+k[:i]for i in range(n))
    seen.setdefault(a,[]).append((ph,z,tr[-1][1]))
 if not seen:print("none")
 for k,l in seen.items():
  print('phase',k,'observed',len(l),'phases',len(set(x[0]for x in l)),'example',l[0],flush=True)
def distributions(L,phase,T,R):
 rng=Random(7)
 h=[]
 for _ in range(R):
  z=rng.randrange(1<<50)
  u=next((t for t,i,p,x in sim(L,phase,z,T) if i < -8),T)
  h.append((u,z))
 print(phase,'max',max(h),'top',Counter(u for u,x in h).most_common(10),{n:sum(u>=n for u,x in h) for n in [8,64,128,256,512,1024,2048,4096]})
if __name__=='__main__':
 import sys
 l=list(map(int,sys.argv[2:]))
 if sys.argv[1]=='s':stats(*l)
 else:
  for ph in l[1:-2]:distributions(l[0],ph,*l[-2:])
