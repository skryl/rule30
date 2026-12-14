from qsym import *
from collections import Counter
from sys import argv
from qbeam import df
def verify(R,cap=20):
 src,dst,n,code,k,p,d,F=R
 a,A=U[src];b,B=U[dst]
 results=[]
 for i,x in enumerate(A[:4]):
  m,Y=vf(tuple(code>>j&1 for j in range(n)),(a,(x,)),cap)
  if not m:return 'before',i
  if not k and any(not z&1 for z in Y):return 'odd',i
  X=(m+k,tuple(p|(z<<k)for z in Y))
  for t in range(d):
   X=advance(X,cap)
   if not X[0]:return 'unsafe',i
   if X[0]>=b and all(z%(1<<b)==B[((F>>(3*i))+t+1)%len(B)]for z in X[1]):break
  else:return 'bad',i
  results.append(t+1)
 return 'ok',results

def load(name):
 for line in open(name):
  if not line.startswith('found'):continue
  L=line.split()
  yield list(map(int,L[1:8]+L[9:]))
if __name__=='__main__':
 path=argv[1];cap=int(argv[2])
 V=sorted(load(path),key=lambda R:(-len(set((R[-1]>>(3*j))&7 for j in range(4))),R[2]+R[4]+2*R[6]))
 C=Counter();ok={}
 for R in V:
  if R[-1] in ok:continue
  u,d=verify(R,cap)
  if u=='ok':
   ok[R[-1]]=R
   print('ok', ''.join(str((R[-1]>>(3*j))&7)for j in range(4)),R,d,flush=True)
  else:C[u,d]+=1
 print(len(ok),C)
