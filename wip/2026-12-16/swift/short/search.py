import itertools,collections
keys = [(q,n,w) for q,n,*w in (map(int,line.split()) for line in open("keys.txt")) if n<=7]
packets=[78,238,26,50,178]
def signals(q,s,off):
 z=packets[s]<<19|q
 out=[]
 for t in range(min(19+off,8-off)):
  out.append((z>>(19+off-t))&1)
  z^=z>>1|z>>2
 return tuple(out)
def rows(off,perms=False):
 # off physical coordinate -18..7.
 for q,n,w in keys:
  x=[signals(q,s,off)for s in range(5)]
  for keys0 in [(0,2,1,3),(0,4,1,3),(0,3,1,4)] if not perms else itertools.permutations(range(5),4):
   group='A' if 2 in keys0 else 'M'
   if group=='A' and keys0[1]!=2:continue
   if -1 in (w[i]for i in keys0) or len(set(w[i] for i in keys0))!=4:continue
   yield (q,n,keys0),group,tuple(sum(x[s][t]<<j for j,s in enumerate(keys0)) for t in range(len(x[0])))
def sets(off,perms=False):
 m=[{}, {}, {}]
 for k,g,r in rows(off,perms):
  if g=='A' and k[2]==(0,2,1,3):m[0].setdefault(r,k)
  m[1 if g=='M' else 2].setdefault(r,k)
 return m
if __name__=='__main__':
 for off in range(-1,-8,-1):
  m=sets(off)
  print("off",off,list(map(len,m)))
  for g in m:
   print(' ',','.join(str(sorted(set(r[t]for r in g))) for t in range(len(next(iter(g))))))
