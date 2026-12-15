from frontgraph import *
from itertools import product
from collections import Counter
def inv_step(z,n,r):
 a,b=r&1,r>>1
 x=0
 for i in range(n-1,-1,-1):
  a,b=((z>>i)&1)^(a|b),a
  x=x|a<<i
 return x
def lengths(p,R,w,T,L=143):
 y,v=get(L)
 n=10*T+160
 x=stretch(cut(y,(p-n)%L,L),L,n)|(R<<n)
 k=n+w
 z=[]
 for t in range(T):
  a=inv_step(x,k,0);g=0
  for s in range(1,4):g|=a^inv_step(x,k,s)
  l=(g&-g).bit_length()-1 if g else k
  p=(p-v)%L
  n+=1
  r=stretch(cut(y,(p-n)%L,L),L,l)
  d=(r^a)&((1<<l)-1)
  i=(d&-d).bit_length()-1 if d else l
  z.append((t+1,i-n,l-n,p,(a>>i)&((1<<(l-i))-1) if d else -1))
  k=l;x=a&((1<<l)-1)
 return z
if __name__=='__main__':
 for x in [48,176]:
  print(x,lengths(18,x,8,40))
