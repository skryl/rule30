from open import *
h=hot(5)
def F(x):
 for t in range(11):x=(x<<1|h.bit(47+39*t-1))^(x|x>>1)
 return x
def branches():
 for r in range(4,15):
  for v in range(8,1<<r,16):
   bs=[{F(i)&15==8 for i in range(v+b*(1<<r),1<<15,1<<(r+1))} for b in (0,1)]
   if all(len(z)==1 for z in bs) and bs[0]!=bs[1]:
    b=int(next(iter(bs[1])))
    yield v|b<<r,r+1
def common(x,m):
 a=F(x);d=0
 for i in range(1<<16):d|=F(x|i<<m)^a
 k=(d&-d).bit_length()-1
 return k,a&((1<<k)-1)
if __name__=='__main__':
 for x,m in branches():
  c=common(x,m)
  d=Counter(F(x|i<<m)&255 for i in range(1<<12))
  print(m-1,x,x>>(m-1),c,d)
