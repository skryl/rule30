from phasesingle import E
def code(n,k,ctrl=1):return n|((k&1)<<4)|((k>>1)&1)<<1|(k>>2)&1|ctrl<<13
for c in [0,1]:
 for i in range(8):
  x=code(0xa4,i,c); y=x
  for _ in range(32):y=E(y)
  assert y==code(0xa4,(i+c)%8,c)
