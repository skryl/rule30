exec(open('qstat-bbell-guardwall.py').read().rsplit('if __name__',1)[0])
import z3,random
def clock(v,n,j,k):
 z=rot(v,n,j)
 return z*((1<<((k+n)//n*n))-1)//((1<<n)-1)&((1<<k)-1)
def search(W,n,t,d,w,timeout=3500,known=None):
 r=random.Random(110106)
 m=2*t+w;s=t-d
 b=2*t+m
 X=z3.BitVec("X",m)
 x=z3.ZeroExt(2*t,X)
 sol=z3.SolverFor('QF_BV')
 sol.set(timeout=timeout)
 M=(1<<(2*t))-1
 phases=[clock(W,n,j-2*t,2*t+1)^(1<<(2*t))for j in range(n)]
 sol.add(z3.Or([z3.Extract(2*t,0,X)==v for v in set(phases)]))
 if known is not None:sol.add(z3.Extract(m-1,2*t,X)==known)
 def eval(u):
  Y=x|(u<<m)
  for _ in range(t):Y=Y^(z3.LShR(Y,1)|z3.LShR(Y,2))
  return z3.Extract(m-s-1,0,Y)
 nxt=z3.Extract(m-1,s,X)
 for v in [0,(1<<(2*t))-1]+[r.getrandbits(2*t)for _ in range(3)]:
  sol.add(eval(v)==nxt)
 count=0
 while (q:=sol.check())==z3.sat:
  val=sol.model()[X].as_long()
  count+=1
  check=z3.SolverFor('QF_BV');Y=z3.BitVec('Any',b)
  goal=z3.substitute(eval(Y),(X,z3.BitVecVal(val,m)))
  check.add(goal!=z3.BitVecVal(val>>s,m-s))
  if check.check()==z3.unsat:
   print('FOUND',n,t,d,w,'phase',phases.index(val&((1<<(2*t+1))-1)),'word',hex(val>>(2*t)),flush=True);return
  new=check.model()[Y].as_long()&((1<<(2*t))-1)
  sol.add(eval(new)==nxt)
  if count>10:break
 print('plain',n,t,d,w,q,count,flush=True)
if __name__=='__main__':
 search(0x616731d99ced277392fc8e7f03e9c0c217,137,11,1,32,known=0xaa9c7f2a)
 search(0x616731d99ced277392fc8e7f03e9c0c217,137,11,1,32)
 for p,a,T in [(3,3,[(11,1),(22,2),(30,6)]),(9,45,[(17,8),(43,7)]),(5,3,[(37,15),(42,10),(47,5),(52,0)])]:
  n,W,_=ring(p,a)
  for t,d in T:
   for w in [16,32,52,2*t+16]:search(W,n,t,d,w)
