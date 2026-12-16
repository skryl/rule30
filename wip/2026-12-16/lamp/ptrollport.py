from ptwheel2 import *
def positions():
 ys=X
 for k in range(20):
  active=[]
  for j in range(210,570):
   bits=[z>>j&1 for z in ys]
   if bits not in ([1,0,1,0],[0,1,0,1]):continue
   e=all(tag(settle(z^(1<<j),120-k),640)==(i^1)for i,z in enumerate(ys))
   if e:active.append((j,bits[0]))
  print(k,active,flush=True)
  ys=[ev(z<<19|W,13)for z in ys]
if __name__=='__main__':positions()
