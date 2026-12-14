from fclass import *
def preimage(y,vanchor,b,t):
 u=vanchor<<b
 for i in reversed(range(b)):
  u ^= ((run(u,t)^y)&(1<<i))
 return u
def guard(x,w,T,k):
 for i in range(1<<(2*T-w+k)):
  u=run(x|(i<<w),T)&((1<<k)-1)
  if i==0:v=u
  if u!=v:return False
 return True
def border(b=9,w=13,T=10,v=4521):
 x=preimage(v,v,b,T)
 print('initial',x&((1<<b)-1),bits(x,b+w),bits(run(x,T)&((1<<w)-1),w),guard(x,b+w,T,w))
 return x
if __name__=='__main__':
 border()
def invstream(z,w,n=5000,b=9,T=10):
 # x E^T shifted b edge repeat through low u; first left bit through iterative extension
 u=z
 for j in range(n):
  u <<=1
  u^=((run(u,T)^(u>>b))&1)
 return u&((1<<n)-1)
def findperiod(u,n):
 return next((p for p in range(1,n//2)if not ((u^(u>>p))&((1<<(n-2*p))-1))),None)
def setup(v=4521,b=9,T=10,n=12000):
 u=invstream(v,13,n,b,T)
 p=findperiod(u,n);print('spatial',p)
 if not p:return None
 pre=((u^(u>>p))&((1<<(n-p))-1)).bit_length()
 q=n-pre-p
 print('prefix',q,'start',bits(u&((1<<min(p,72))-1),min(p,72)))
 z=u&((1<<p)-1);x=z;r=0
 while True:
  r+=1;x=ring(p,x)
  if x==z:break
  if r>100000:raise ValueError('bad')
 print('temporal',r)
 return p,z,r,q
if __name__=='__main__':setup()
