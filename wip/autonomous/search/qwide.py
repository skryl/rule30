from qcheap import *
from watched import tick
def preload(x,rounds):
 for _ in range(rounds):x=M(x)
 return x
def verifyR(R,N=100,rounds=0):
 src,dst,n,code,k,p,d,F=R
 w,X=U[src]
 def check(i):
  for _ in range(N):
   x=preload(X[i]|(r.getrandbits(120)<<w),rounds)
   for j in range(n):
    c=(code>>j)&1
    if not c and x&1:return False
    x=tick(c,x)
   x=(x<<k)|p
   if not x&1:return False
   x=preload(x,d)
   if x%(1<<w)!=X[((F>>3*i)+d)%4]:return False
  return True
 return [check(i)for i in range(4)]
if __name__=='__main__':
 for R in load('qperm11.log'):
  print(R[2:5],verifyR(R,128),verifyR(R,128,4),flush=True)
