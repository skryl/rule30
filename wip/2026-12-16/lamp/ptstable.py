from ptlow import *
import random
def stable(seed=0,count=25,t=500,width=1000):
 rng=random.Random(seed)
 for i in range(count):
  x=norm(0)|rng.getrandbits(7*t+width+80)<<20
  for r in range(t):x=ev(x<<19|W,13)
  v=[]
  for r in range(11):
   v.append(x&((1<<width)-1));x=ev(x<<19|W,13)
  yield v
def first(v):return (v&-v).bit_length()-1
def locate(v):
 out=[]
 for i in range(1000):
  if all((z>>i&((1<<20)-1)) in [norm(j)for j in range(5)]for z in v[:5]):
   out.append((i,[P.index(z>>(i+12)&255)for z in v[:5]]))
 return out
def fmt(z,n,w):return format(z>>n&((1<<w)-1),'0%db'%w)[::-1]
if __name__=='__main__':
 seen={}
 for v in stable():
  z=first(v[0]^v[5])
  if not seen:base=v
  r=first(v[0]^base[0])
  p=v[0]&((1<<600)-1)
  if p in seen:continue
  seen[p]=1;print('sample',len(seen),'delta',r,'self',z,
                     [first(v[i]^v[(i+1)%5])for i in range(5)],locate(v))
  print(fmt(v[0],185,110))

