import itertools
from pairs15 import *
def un(z):return [(z>>(2*j))&3 for j in range(4)]
Q=[' '.join(map(str,z))for z in itertools.permutations(range(4))]
def candidates(filename):
 rows=[];groups=[];partials=[]
 for r in open(filename):
  parts=r.split()
  if len(parts)!=4:continue
  a,b,j,w=parts
  a,b=map(lambda z:un(int(z)),(a,b))
  if len(set(a))==len(set(b))==4:
   groups.append((a,b,j,w))
  if len(set(a))!=3 or len(set(b))!=3:continue
  for d in itertools.permutations(range(4)):
   edges=list(zip(d,d[1:]))
   if sorted(zip(a,b))==sorted(edges+[edges[1]]):
    pre=[]
    for h in [0,1,1,2]:
     i=next(i for i,p in enumerate(zip(a,b))if p==edges[h]and i not in pre)
     pre.append(i)
    rows.append((int(pre!=list(range(4)))+int(d!=(0,1,2,3)),pre,d,a,b,j,w))
   elif set(zip(a,b))==set(edges):
    partials.append((a,b,j,w))
 print('adders',len(rows),'other',len(partials),'perms',len(groups))
 print(sorted(rows)[:4],partials[:2],groups[:2])
 return rows,groups
if __name__=='__main__':r,g=candidates('space15.30')
