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

import itertools
def table(q,a,b,d,e,I):
 t=[]
 for z in [a,b]:
  out=[]
  for vals in itertools.product(range(2),repeat=len(I)):
   w=12
   v=z
   for i,vv in zip(I,vals):v=v&~(1<<i)|vv<<i
   for p in q:
    y=(v<<19)|p
    w,_=best(y,w+19,13);v=ev(y,13)
   x=v%4096
   out.append('1'if x==d and w>=12 else '0'if x==e and w>=12 else 'X')
  t.append(''.join(out))
 return '/'.join(t)
if __name__=='__main__':
 for t in rec:
  q,a,b,d,e=t
  print(q)
  sites=[i for i in range(12)if ((a^b)>>i&1)==0]
  for I in itertools.combinations(sites,2):
   s=table(*t,I)
   if 'X'not in s and all('0'in w and '1'in w for w in s.split('/')):print(I,s)
