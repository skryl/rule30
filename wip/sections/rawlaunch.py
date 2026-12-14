from motion101 import *
def state(q,w,a,b,j):
 x=S(q,1,b).patch(w,a).patch(-j-w,0)
 print(q,w,a,b,j,'width',x.n,'word',x.w,'bit',x.w.bit_length())
 y=x
 for t in range(45):
  z=y.norm()
  print(t,y.n,y.r,len(y.q),z.ph%101 if z else -1,z.n if z else -1)
  if z and z.n>=2 and z.ph%101==93 and z.w&3==2:
   print('time',t,'index',j+y.n-z.n-3,'length',y.n,'width',y.n-z.n+2,'last',y.w);break
  y=y.next()
for b in [0,1]:state(44,18,38625,b,-80)
