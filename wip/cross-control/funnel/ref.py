exec(open('radius/check.py').read().split('for n in [')[0])
from collections import Counter
from itertools import product
def openGate(x,n=1,d=0):
 z=evolve(BLOCK|(x<<28),14)
 for _ in range(15+d+14*n):
  z=drive(z,509,10)>>1
 y=drive(z,114629038077,37)
 assert y&1==x&1 and (not y&1 or not y&2)
 return y
def store(y):
 j=drive(y,1,1)<<1
 r=drive(j,11,4)
 assert r&1==(1-((y>>1|y>>2)&1) if y&1 else y>>1&1)
 return r
def resume(w,s=None):
 if s!=None:w=(w&~1)|s
 return openGate(line(w,0))
def branch(x):
 y=openGate(x)
 w=store(y)
 g,h=resume(w,0),resume(w,1)
 return y&1,w&1,store(g)&1,store(h)&1
if __name__=='__main__':
 print(Counter(branch(x) for x in range(512)))
