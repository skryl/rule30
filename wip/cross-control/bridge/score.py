exec(open('radius/check.py').read().split('for n in [')[0])
from itertools import product
import sys
def positions(x): return [i+1 for i in range(64) if x>>i&1]
mask64=2**64-1
for file in sys.argv[1:]:
 for st in open(file):
  w,p,s,a,b=map(int,st.split()[1:])
  print('basis',w^b,p,s,a,b,*(positions(k&~(w^b)) for k in [p,s,a,b]))
  maps={};cross=0;extra=0;change=0
  for P,Q,A,B in product(range(2),repeat=4):
   x=(w^b) ^ p*P ^ s*Q ^ a*A ^ b*B
   y,v=cycle(x,1,2); z=head(y,3)
   C=head(tail(z&~1,3),4); D=head(tail(z|1,3),4)
   t=tail(drive(D,1,1),4); E=head(tail(head(t,1),1),2)
   assert (not(P or Q))== y&1 and (A,1-B)==(C>>1&1,E>>1&1)
   assert (v>>1)==int(not P and Q)
   A2,d=cycle(tail(drive(C,1,1),4),1,2)
   aa,dd=cycle(tail(drive(C^2,1,1),4),1,2)
   assert A2&1==A
   if aa&1!=A:cross+=1
   if d>>1==0:extra+=1
   # first answer change at t767 propagates?
   H=head(tail(head(x,1),1),2)
   V=drive(H,1,1)^1
   WW=head(tail(V,2),3)
   HH=head(tail(WW,3),4)
   bb,_=cycle(tail(drive(HH,1,1),4),1,2)
   if bb&1 == (A if y&1 else B):change+=1
   for key,u in zip('xyzCDtE',[x,y,z,C,D,t,E]):
    for name,bit in zip('QAB',[Q,A,B]):
     maps[key,name]=maps.get((key,name),-1)&(u if bit else ~u)
  print('diagnose',cross,extra,change)
  for name in 'QAB':print(name,*(''.join(str(i)+',' for i in range(4000) if maps[key,name]>>i&1) or '-' for key in 'xyzCDtE'))
