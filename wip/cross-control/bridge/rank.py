exec(open('radius/check.py').read().split('for n in [')[0])
from itertools import product
import sys
def pos(w):return tuple(i for i in range(w.bit_length()) if w>>i&1)
def find(mask,labels):
 z=[-1]*4
 for row,label in zip(mask,labels):
  for j,b in enumerate(label):
   z[j]&=row if b else ~row
 return z
def score(data):
 w,p,s,a,b=data
 base=w^b
 args=list(product(range(2),repeat=4))
 xs=[base^p*P^s*Q^a*A^b*B for P,Q,A,B in args]
 init=find(xs,args)
 if not all(init):return
 z=[]
 for x in xs:
  y,v=cycle(x,1,2)
  z.append(head(y,3))
 m=find(z,args)
 if not m[2] or not m[3]:return
 result=0;differ=0;ongoing=0
 for x,(P,Q,A,B) in zip(xs,args):
  H=head(tail(head(x,1),1),2)
  V=drive(H,1,1)^1
  WW=head(tail(V,2),3)
  HH=head(tail(WW,3),4)
  bb,_=cycle(tail(drive(HH,1,1),4),1,2)
  if bb&1 == (A if (P|Q)==0 else B):result+=1
  if A!=B and bb&1==(A if (P|Q)==0 else B):differ+=1
 print(result,differ,'raw',(base,p,s,a,b),'low',[pos(v)for v in init],'high',[pos(v)for v in m],flush=True)
for st in open(sys.argv[1]):score(tuple(map(int,st.split()[1:])))
