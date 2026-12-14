from sv import *
from watch_vault import program
from watch_ray import hop,key
from watch_duet import integer
def stepz(X,parts,cap):
 for h,p in parts:
  n,A=X
  k=len(h)
  U=integer(h[::-1])if h else 0
  X=vf(p,(n+k,tuple(u<<k|U for u in A)),cap)
  if not X[0]:return None
 return X
def initial(A):
 return [(PRE[v][0],(PRE[v][1],))for v in A]
def hstep(X,cap):
 n,A=X
 C=[]
 for x in A:
  C.extend((hop(x|(j<<n))%(1<<n)for j in range(4)))
 A=set(C)
 while len(A)>cap:
  n-=1;A={y%(1<<n)for y in A}
 return n,tuple(A)
def trace(A,B,cap=64):
 for i in range(500):
  P={key(y)for n,X in A for y in X}
  Q={key(y)for n,X in B for y in X}
  if len(P)!=1 or len(Q)!=1:return 'bad',i,P,Q
  if P!=Q:return 'ok',i,P,Q
  A=[hstep(x,cap)for x in A]
  B=[hstep(x,cap)for x in B]
  if min(n for n,x in A+B)<2:return 'stall',i
def check(A,B,prog,cap=24):
 R=[stepz(x,prog,cap)for x in A+B]
 if any(z==None for z in R):return 'blocked'
 return [v[0]for v in R],trace(R[:len(A)],R[len(A):])
if __name__=='__main__':
 for c in (24,64,128):
  for a,b in [((1,),(4,)),((1,3),(4,)),((0,),(1,)),((1,),(3,)),((0,),(4,))]:
   for cmd in ([],[(0,0)],[(0,1)],[(0,0),(0,0)]):
    print(c,a,b,cmd,check(initial(a),initial(b),program(cmd),c),flush=True)
