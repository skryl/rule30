exec(open('radius/check.py').read().split('for n in [')[0])
from collections import Counter
def test(x,n,k=23,c=7210672,r=129103):
 t=evolve(BLOCK|(x<<28),14)
 for _ in range(n):t=drive(t,509,10)>>1
 for i in range(k):
  assert c>>i&1 or t&1==r>>i&1
  t=drive(t,c>>i&1,1)
 b=t&1;A=t>>1&1;B=t>>2&1
 assert b==x&1 and (not b or not A)
 z=drive(t,1,1)
 y=drive(z,1,1)
 assert z&1==(not b and not A)
 assert y&1==(b and B)
 return t&7
for hops in [0,1,14,28]:
 print(hops,Counter(test(x,hops) for x in range(256)))
