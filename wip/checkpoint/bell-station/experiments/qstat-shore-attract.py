exec(open('qstat-shore-upper.py').read().rsplit('if __name__',1)[0])
from collections import Counter
def attract(k=12,p=22):
 L=list(range(260))
 delays=[0]*260
 for b in range(50):
  L=[j for j in L if permits(j,k,p,900,b)!=z3.unsat]
  print('before',b,'offsets',len(L),L[:15],flush=True)
  for j in L:delays[(j-105*b)%260]=b+1
  if not L:break
 return delays
def drift(D):
 todo=set(range(260))
 while todo:
  p=[];j=next(iter(todo))
  while j in todo:
   todo.remove(j);p.append(j)
   j=(j+1+105*D[j])%260
  if j in p:
   q=p[p.index(j):];dt=sum(D[j]for j in q)
   print('cycle',len(q),dt,'v',len(q)/max(1,dt),'nodes',q[:20])
if __name__=='__main__':
 D=attract();print('table',D)
 drift(D)
