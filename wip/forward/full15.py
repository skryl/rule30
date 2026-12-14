from gather15 import *
from states15 import *
def val(w,s):
 a,y=split(tuple(map(int,s)),w)
 return ''.join(map(str,a)),{''.join(map(str,split(t,y)[0]))for t in S},''.join(map(str,y))
def full(filename):
 g=[]
 D=defaultdict(dict)
 from itertools import combinations
 for line in open(filename):
  if not line.startswith('cycle'):continue
  _,l,w,t,trans=line.split()
  tr=dict(p.split('->')for p in trans[:-1].split(','))
  keep=sorted(q for q in tr if val(w,q)[1]=={tr[q]})
  for s in combinations(keep,5):
   if not all(tr[i]in s for i in s):continue
   h=tuple(s.index(tr[i])for i in s)
   D[s][w]=h,t
 for s,d in D.items():
  for a,b in combinations(d,2):
   h,t=d[a];k,u=d[b]
   if sum(h[i]!=k[i] for i in range(5))<2 or len(group((h,k)))<120:continue
   cost=100*(len(a)!=len(b))+50*(t!=u)+len(a)+len(b)
   g.append((cost,s,t,u,a,b,h,k))
 print('full',len(g),len(D))
 for z in sorted(g)[:12]:print(z)
 return g,D
if __name__=='__main__':g,D=full(sys.argv[1])
