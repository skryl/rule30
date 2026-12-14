from motion101 import *
def run(q,v,b,n=100,B=16):
 y=S(q,1,b).patch(2*n+30,v)
 for t in range(n+1):
  z=y.norm()
  if z is None or z.n<2:return None
  if z.ph%101==93 and z.w&3==2:
   j=z.ph-11*t-q-3
   return (10*j+9*t,t,j,z.n)
  y=y.next(B)
 return None
if __name__=='__main__':
 for q in range(101):
  v=run(q,0,1-(z>>(q%101)&1),200)
  if v:print('single',q,v)
