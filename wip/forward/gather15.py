from collections import defaultdict,Counter
import sys,itertools
def group(gs):
 i=tuple(range(len(gs[0])));q=[i];d={i:''}
 for g in q:
  for j,h in enumerate(gs):
   t=tuple(h[z] for z in g)
   if t not in d:q.append(t);d[t]=d[g]+str(j)
 return d
def gather(filename,n=5):
 D=defaultdict(dict)
 for line in open(filename):
  if not line.startswith('cycle'):continue
  _,l,w,t,trans=line.split()
  tr=dict(p.split('->')for p in trans[:-1].split(','))
  for s in itertools.combinations(sorted(tr),n):
   if not all(tr[i]in s for i in s):continue
   h=tuple(s.index(tr[i])for i in s)
   if h not in D[s]or len(D[s][h][0])>len(w):D[s][h]=w,t
 print('coverage',sum(len(d)for d in D.values()),len(D),max(map(len,D.values()),default=0))
 print('decile',Counter(len(d)for d in D.values()))
 sol=[]
 for s,d in D.items():
  for a,b in itertools.combinations(d,2):
   if len(group((a,b)))<120:continue
   cost=len(d[a][0])+len(d[b][0])
   sol.append((cost,s,a,b,d[a],d[b]))
 print('S5',len(sol))
 for x in sorted(sol)[:8]:print(x)
 return D,sol
if __name__=='__main__':D,sol=gather(sys.argv[1])
