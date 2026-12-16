from ptearly import *
from array import array
with open('safe19.bin','rb') as f: safe=set(array("i",f.read()))
def final(q,z):
 w=12
 for p in q:
  y=(z<<19)|p
  w,_=best(y,w+19,13);z=ev(y,13)
 return z%4096,w
def trial(z):
 q,a,b,d,e=z
 for i in range(57):
  j,k=divmod(i,19)
  r=list(q);r[j]^=1<<k
  if r[j] not in safe:continue
  x,w=final(r,a);y,v=final(r,b)
  if min(w,v)>=12 and (x,y) in [(e,d),(d,d),(e,e)]:yield j,k,x,y,r
if __name__=='__main__':
 for z in rec[:6]+list(closure()):
  seq=list(trial(z));print(z[0],len(seq),[(j,k,x,y)for j,k,x,y,_ in seq][:10])

