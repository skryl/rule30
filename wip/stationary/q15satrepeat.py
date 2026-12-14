import sys
sys.path[:0]=['mixer','lifetime','sampled','pkg']
from quick_mixer import *
from pysat.solvers import Solver
def test(program,cycles=1,W=32):
 n=54*len(program)*cycles
 def lit(x,t,a):return (x*n+(t%n)+1)*(2*a-1)
 with Solver(name='g4')as s:
  for t in range(n):
   op=program[(t//54)%len(program)];j=t%54
   C,Q=PAIRS[op];c=C>>j&1;q=Q>>j&1
   s.add_clause([lit(0,t,c)])
   if not c:s.add_clause([lit(1,t,q)])
   if j==0 and op=='sample':s.add_clause([lit(7,t,0)])
   if j==19 and op=='sample':s.add_clause([lit(10,t,0)])
  s.add_clause([lit(16+i+W,0,1) for i in range(len(KEYS[0]))])
  for i,z in enumerate(KEYS[0]):
   for j in range(16):
    s.add_clause([lit(16+i+W,0,0),lit(j+1,0,(z>>j)&1)])
  for x in range(1,W):
   for t in range(n):
    for a in range(2):
     s.add_clause([lit(x-1,t,1-a),lit(x,t,0),lit(x,t+1,1-a)])
     for b in range(2):
      s.add_clause([lit(x-1,t,1-a),lit(x,t,1),lit(x+1,t,1-b),lit(x,t+1,a^b)])
   if not s.solve():print('conflict',x,flush=True);return
   if x%8==0:
    b=s.get_model()
    cols=[sum(int(b[i*n+t]>0)<<t for t in range(n))for i in range(x+1)]
    print('width',x,'period',len(cols)-len(set(cols)),'total',s.accum_stats()['conflicts'],flush=True)
  print('possible',W)
test(['sample','emit'],1,144)
