from ptcatch import *
from ast import literal_eval
Q=literal_eval(open('ptcatch.log').read().split(' q ')[1].split('\n')[0])
def lanes(q=Q):
 t=len(q);w=strip(tuple(q))
 a=list(orbit())
 out=[]
 for i in [6,1]:
  z=int(w[::-1],2)|(a[i]<<len(w))
  x=ev(z,153)
  for flip in [0,1]:
   y=x^(flip<<(len(w)-1))
   out.append(ev(y,13*t-153))
 return out
def report(q=Q):
 a,e,b,d=lanes(q)
 return [first(a^b),first(a^d),first(b^e),first(a^e),first(b^d)], [v&((1<<57)-1)for v in (a,e,b,d)]
if __name__=='__main__':
 for k in range(34,43):print(k,report(Q[:k]))

