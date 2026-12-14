from q15lag import *
def one(x,N,rng):
 k=sim(x,N);best=(0,0)
 if k>=N:return x
 H=round(27*k+18);a=int(13*(k+1)**0.5)
 for b in range(600):
  w=1 if b<120 else 20
  j=round(rng.gauss(H,a)) if b<300 else round(rng.uniform(18,35*k+95))
  if j<16:continue
  y=x^(max(1,rng.getrandbits(w))<<j)
  l=sim(y,k+1)
  if l==k+1:
   print('hit',sim(y,N),'trials',b+1,'width',y.bit_length(),'j',j,'x',hex(y),flush=True)
   return y
  if b%25==24:x=x^(1<<(H+4*a+rng.randint(0,9)))
 return None
def grow(x,N,s=17):
 rng=random.Random(s);prev=[];fails=0
 while x and sim(x,N)<N and fails<6:
  prev.append(x)
  x=one(x,N,rng)
  if not x:
   del prev[-2:]
   if prev:x=prev[-1]
   fails+=1
if __name__=='__main__':grow(X0,55)
