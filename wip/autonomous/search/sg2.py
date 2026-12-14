from qhidden import *
def presets(path='qhival_47.log'):
 for line in open(path):
  a,b,n,c,k,p,d,*ms=map(int,line.split())
  yield (n,c,k,p,d),tuple(frozenset(j for j in range(16)if u>>j&1)for u in ms)
def turn(U,k):return tuple(sorted(rotate(i,k)for i in U))
def act(U,R):return tuple(sorted(set.union(set(),*(R[i] for i in U))))
def ans(U,V):
 if not U or not V:return
 if len({u%4 for u in U+V})>1:return
 for k in range(8):
  a,b=turn(U,k),turn(V,k)
  if a[0]%4!=2:continue
  if a==(2,) and 2 not in b or b==(2,) and 2 not in a:yield k,a,b
def good(R,A,B):
 U,V=act(A,R),act(B,R)
 for k,a,b in ans(U,V):yield k,a,b
if __name__=='__main__':
 Q=list(presets())
 for C,D in (('pair',((3,7,11,15),(1,5,9,13))),('raw',((3,11,15),(1,9,13))),('rawsmall',((3,11),(1,13)))):
  X=[]
  for t in range(8):
   A,B=(turn(J,t)for J in D)
   for r,m in Q:
    for k,a,b in good(m,A,B):
     z=r[-1]+((k-r[-1])%8)
     X.append((30*(z+t)+r[0],t,r,z,a,b))
  print(C,len(X),sorted(X)[:8],flush=True)
