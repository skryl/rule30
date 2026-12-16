from ptraw import *
from mpgen import best
from recurrent import _evolve as ev
def variants(q,a,b,d,e):
 result=[]
 for i in range(12):
  out=[]
  for z in [a,b]:
   z^=1<<i
   w=12
   for p in q:
    y=(z<<19)|p
    w,_=best(y,w+19,13);z=ev(y,13)
   out.append((z%4096,w))
  if all(w>=12 and z in (d,e) for z,w in out):
   result.append((i,(a>>i)&1,(b>>i)&1,*[int(z==d)for z,w in out]))
 return result
if __name__=='__main__':
 for t in rec:
  print(t[:3],variants(*t))

