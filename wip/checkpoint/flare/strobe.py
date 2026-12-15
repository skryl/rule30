from open import *
from collections import Counter
def run0(o,p,x,K):
 z=None;r=[]
 for t in range(K+1):
  tt=(t+p)%11
  w=x&o.mask
  if w in o.add[tt] and z is None:z=(t,*o.add[tt][w])
  r.append(w)
  x=((x<<1)|o.h.bit(o.bkg(t+p)-1))^(x|x>>1)
 return z,tuple(r)
def count(o,p,x,T=11):
 c=Counter()
 for ext in range(1<<T):
  z,r=run0(o,p,x|(ext<<o.w),T)
  c[z,r[-1]]+=1
 print(p,x,c)
def matrix(p,w):
 o=Open(p,w);o.reach();o.split()
 for j in range(11):
  for x in sorted(o.hold[j]):
   count(o,j,x)
if __name__=='__main__':matrix(8,4)
