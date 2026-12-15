from route import *
from aperture import F
from random import Random
h=hot(5)
def shielding():
 q={176,432}
 while True:
  z=q
  for t in range(11):z=run(h,18,t,0,z,9,False)
  if z<=q:break
  q=q|z
 for t in range(11):
  yield q
  q=run(h,18,t,0,q,9,False)
R=list(shielding())
V={p:(next(s for s in range(11) if (18+39*s-47-p)%143==0)) for p in range(-3,289,13)}
def y(t):return cut(h.y,(47+39*t)%143,143)
def alarm(x,T,label=False):
 for t in range(T+1):
  b=y(t)
  if t%11==0 and x&15!=8:
   return t,1,None
  for p,q in V.items():
   if p<0:
    a=((x<<-p)|(b>>(143+p)))&511
   elif p+9>143:break
   else:
    if (x^b)&((1<<p)-1):break
    a=(x>>p)&511
   if a in R[(q+t)%11]:return t,0,(p,a)
  x=(x<<1|h.bit(46+39*t))^(x|x>>1)
 return T,-1,None
def single(T):
 c=Counter();mx={}
 base=stretch(y(0),143,T+512)
 for i in range(4,147):
  for a in [0,1]:
   z=base^(1<<i)^(a<<(i+1))
   t,b,k=alarm(z,T)
   c[b]+=1
   if b not in mx or t>mx[b][0]:mx[b]=t,i,a,k
   if b<0:print('unknown',i,a)
 print(c,mx)
if __name__=='__main__':
 single(2200)
