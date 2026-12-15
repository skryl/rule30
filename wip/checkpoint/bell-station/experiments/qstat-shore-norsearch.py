exec(open('qstat-shore-nor.py').read().rsplit('if __name__',1)[0]);import z3

def search(T,P,rounds,L):
 n=T*rounds
 Y=z3.BitVec('Y',L+n);X=z3.BitVec('X',L)
 py=z3.ZeroExt(n,X)
 M=(1<<n)-1;r=Random(T+L)
 s=z3.SolverFor('QF_BV');s.set(timeout=2500)
 def good(y):
  w=py|(y<<L);G=[]
  for j in range(rounds):
   G.append(z3.Extract(1,0,w)!=0)
   w=z3.ZeroExt(T,w)<<T|P
   for _ in range(T):w^=z3.LShR(w,1)|z3.LShR(w,2)
   w=z3.Extract(L+n-1,0,w)
  G.append(z3.Extract(L-1,0,w)==X)
  return z3.And(*G)
 for v in [0,M]+[r.getrandbits(n)for _ in range(6)]:s.add(good(v))
 count=0
 while (q:=s.check())==z3.sat:
  count+=1;x=s.model()[X].as_long();a=z3.SolverFor('QF_BV');a.set(timeout=5000)
  a.add(z3.Not(z3.substitute(good(Y),(X,z3.BitVecVal(x,L)))))
  p=a.check()
  if p==z3.unsat:print('FOUND',T,rounds,L,hex(x),flush=True);return True
  if p==z3.unknown:break
  s.add(good(a.model()[Y].as_long()&M))
  if count>12:break
 print('done',T,rounds,L,q,count,flush=True)
if __name__=='__main__':
 for T in [11,10,7,8,13,12]:
  p=gate(T)
  for q in [1,2,3]:
   if any(search(T,p,q,m)for m in [8,16,32]):break
