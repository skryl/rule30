from sg2 import *
Q=list(presets())
for t in range(0,4):
 A,B=(turn(J,t)for J in ((3,7,11,15),(1,5,9,13)))
 for r,m in Q:
  if r[0]%2 and 'odd' not in argv:continue
  U,V=act(A,m),act(B,m)
  if not U.isdisjoint(V) if isinstance(U,set) else set(U)&set(V):continue
  if len({u%4 for u in U+V})>1:continue
  k=(2-U[0])%4
  if 2 in turn(U+V,k): continue
  z=r[-1]+((k-r[-1])%4)
  print(t,*r[:4],z,0)
