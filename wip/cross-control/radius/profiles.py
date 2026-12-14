exec(open('radius/check.py').read().split('for n in [')[0])
from itertools import product
import sys
def positions(x): return [i+1 for i in range(64) if x>>i&1]
for file in sys.argv[1:]:
 for st in open(file):
  w,s,a,b=map(int,st.split()[1:])
  print('basis',w^s,s,a,b,*(positions(k) for k in [s,a,b]))
  maps={}
  for P,Q,A,B in product(range(2),repeat=4):
   x=(w^s) ^ s*Q ^ a*A ^ b*B ^ P
   y,v=cycle(x,1,2); z=head(y,3)
   C=head(tail(z&~1,3),4); D=head(tail(z|1,3),4)
   t=tail(drive(D,1,1),4); E=head(tail(head(t,1),1),2)
   assert (not(P or Q))== y&1 and (A,B)==(C>>1&1,E>>1&1)
   for key,u in zip('xyzCDtE',[x,y,z,C,D,t,E]):
    for name,bit in zip('QAB',[Q,A,B]):
     maps[key,name]=maps.get((key,name),-1)&(u if bit else ~u)
  for name in 'QAB':print(name,*(''.join(str(i)+',' for i in range(4000) if maps[key,name]>>i&1) or '-' for key in 'xyzCDtE'))
