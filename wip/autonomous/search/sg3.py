from sg2 import *
Q=list(presets())
for t in range(0,4):
 A,B=(turn(J,t)for J in ((3,7,11,15),(1,5,9,13)))
 for r,m in Q:
  if r[0]%2 and 'odd' not in argv:continue
  for k,a,b in good(m,A,B):
   z=r[-1]+((k-r[-1])%8)
   print(t,*r[:4],z,int(a==(2,)))
