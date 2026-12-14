from retlift import *
from collections import Counter
def enumerate_p(P,limit):
 q=[(1,0,0)];idx={q[0]:0};D=[0];C=Counter()
 for i,u in enumerate(q):
  for b in range(2):
   v=lift(u,b)
   if v[0]>P:continue
   if v in idx:
    C[u[0],D[i],D[idx[v]]]+=1
   else:
    idx[v]=len(q);q.append(v);D.append(D[i]+1)
  if i>=limit:break
 print(P,len(q),max(D),Counter(u[0]for u in q),len(C),C.most_common(10),flush=True)
 return q
for p in range(1,12):
 q=enumerate_p(2**p,1000000)
 if len(q)>500000:break
