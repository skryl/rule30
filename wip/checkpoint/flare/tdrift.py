from random import Random
from collections import Counter
def parse(path='tdomains.txt'):
 for l in open(path):
  n,L,v,*a=map(int,l.split())
  yield n,L,v,a
def row(a,p):
 return sum(((x>>p)&1)<<(len(a)-1-j) for j,x in enumerate(a))
def stretch(y,n,l):
 return y*((1<<((l//n+1)*n))-1)//((1<<n)-1)&((1<<l)-1)
def cut(x,r,L):
 return ((x>>r)|(x<<(L-r)))&((1<<L)-1)
def H(x):return x^(x>>1|x>>2)
def motion(y,L,x,T):
 K=2*T+80
 r=stretch(y,L,K)
 u=stretch(y,L,2*K+64)
 w=r|(x<<K)
 mask=(1<<(K+64))-1
 z=[]
 for t in range(T+1):
  if not t%(T//8):
   q=(u^w)&mask
   z.append((q&-q).bit_length()-1+t-K)
  w=H(w);u=H(u)
 return z
def screen(a,n,L,T,R):
 rng=Random(13)
 rows=[row(a,p) for p in range(n)]
 d=[motion(cut(rng.choice(rows),rng.randrange(L),L),L,rng.randrange(1<<64),T) for _ in range(R)]
 q=[k[-1]-k[2] for k in d]
 return min(q),max(q),sum(q)/R,len(set(q)),sum(v>=0 for v in q)
if __name__=='__main__':
 import sys
 T=int(sys.argv[1]);R=int(sys.argv[2])
 for n,L,v,a in parse(sys.argv[3] if len(sys.argv)>=4 else 'tdomains.txt'):
  if v:
   print(n,L,v,*screen(a,n,L,T,R),flush=True)
