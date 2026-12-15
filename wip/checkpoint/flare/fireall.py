from glide import *
def matchH(x,w,p,B,c):
 y=x^B
 if y==0:return
 l=(y&-y).bit_length()-1
 for a in range(max(0,l-c.w+1),min(l,w-c.w)+1):
  t=c.ps[(p+a)%c.L]
  if t>=0 and ((x>>a)&c.mask) in c.ss[t]:return a,t
def prep(c):
 c.ps=[-1]*c.L;c.ss=[None]*c.T;c.mask=(1<<c.w)-1
 for t,S in c.branches():
  if t<c.T:
   c.ps[c.pos(t)%c.L]=t;c.ss[t]=S
 return c
def run(c,p,x,w,T=80):
 b=(p-T)%c.L
 u=stretch(cut(c.y,b,c.L),c.L,T)
 r=x<<T|u
 n=T+w
 for t in range(T):
  ph=(b+c.v*t)%c.L
  z=stretch(cut(c.y,ph,c.L),c.L,n)
  j=matchH(r,n,ph,z,c)
  if j:
   return t,j[0]-T,j[1]
  k=c.bit(ph-1)
  n-=1-(r>>(n-1)&1)
  r=((r<<1|k)^(r|r>>1))&((1<<n)-1)
def try1(c,h,p):
 q=dict(c.branches())
 for t,S in q.items():
  if t==c.T:continue
  ph=c.pos(t)%c.L
  for m in range(2,c.w+1):
   for x in range(1<<m):
    if not all(i in S for i in range(x,1<<c.w,1<<m)):continue
    b=1<<(m-1)
    y=x^b
    r=run(h,ph,y,m)
    if r:
     print('found',ph,t,x,y,m,*r)
     if False:return True
if __name__=='__main__':
 h=prep(hot(5))
 for p in [18,2,17,16,19]:
  if try1(cold(11,p=p),h,p):break
