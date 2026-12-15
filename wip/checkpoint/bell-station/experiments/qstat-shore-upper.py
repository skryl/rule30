exec(open('qstat-bbell-gate260.py').read().rsplit('if __name__',1)[0])
import z3
def permits(j,k,p=30,tol=500,before=0):
 s=z3.SolverFor('QF_BV')
 s.set(timeout=tol)
 X=[z3.BitVec('x'+str(i),k)for i in range(2*p+1)]
 val=lambda x,i:z3.Extract(i,i,x)
 for i,y in enumerate(X):
  r=j+105*(i-before)
  b=read(r-1)
  if not b:s.add(val(y,0)==read(r))
  if i==before:s.add(val(y,0)!=read(r))
  if i==2*p:continue
  out=((y<<1)|b)^(y|z3.LShR(y,1))
  s.add(z3.Extract(k-2,0,X[i+1])==z3.Extract(k-2,0,out))
  s.add((val(X[i+1],k-1)^val(y,k-2))|val(y,k-1)==val(X[i+1],k-1)^val(y,k-2))
 q=s.check()
 return q
if __name__=='__main__':
 L=range(260)
 for k,p in [(4,8),(6,12),(8,20),(12,30),(16,40),(20,60),(40,120)]:
  v=[(j,permits(j,k,p)) for j in L]
  L=[j for j,q in v if q!=z3.unsat]
  print('k p',k,p,'allowed',len(L),'unknown',sum(q==z3.unknown for j,q in v),'offsets',L[:40],flush=True)
  if not L:break
