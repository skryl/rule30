import sys,random
sys.path[:0]=['mixer','lifetime','sampled','pkg']
from quick_mixer import *
from quick_sample import tables
CC=PAIRS['sample'][0]+(PAIRS['emit'][0]<<54)
CS=[CC>>i&1 for i in range(108)]
X0=264542888
def sim(x,N):
 for c in CS[24:54]:x=((x<<1)|c)^(x|x>>1)
 for j in range(N):
  for c in CS[:19]:x=((x<<1)|c)^(x|x>>1)
  if x&512:return j
  for c in CS[19:]:x=((x<<1)|c)^(x|x>>1)
 return N
def extent(N,b=10):
 for k in range(1,N+1):
  t=49+108*k
  v=[]
  for r in range(b):
   a=random.getrandbits(3*t+64);w=a^(1<<(t+10))
   for i in range(t):
    a=(a<<1)^(a|a>>1);w=(w<<1)^(w|w>>1)
   v.append(t+11-(a^w&-1).bit_length()if False else t+11-((a^w)&-(a^w)).bit_length())
  print(k,min(v),sum(v)//b,max(v))
def extend(x,N):
 rng=random.Random(17)
 k=sim(x,N)
 print('init',k,hex(x))
 while k<N:
  for i in range(300):
   j=int(rng.gauss(30*k+16,2*k+20));j=max(16,j)
   y=(x&((1<<j)-1))|(rng.getrandbits(48)<<j)
   l=sim(y,N)
   if l>k:
    k=l;x=y;print('hit',k,'trials',i+1,'width',x.bit_length(),'x',hex(x),flush=True);break
  else:break
 return x
if __name__=='__main__':
 extent(8)
 extend(X0,15)
