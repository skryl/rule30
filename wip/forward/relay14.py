from itertools import product
from collections import deque
f=((0,2),(2,0),(2,1))
def tick(s,x):
 t=[]
 for q in s:q=f[q][x];t.append(q);x=int(q==2)
 return tuple(t)
def search(m=3,limit=500000):
 seeds=set(product(range(3),repeat=m))
 init=(tuple(sorted((0,)+s for s in seeds)),tuple(sorted((2,)+s for s in seeds)))
 D={init:''};q=deque([init]);profile={};done={}
 while q and len(D)<limit:
  s=q.popleft();w=D[s]
  if len(s[0])==len(s[1])==1 and s[0][0][0]==s[1][0][0]:
   z=s[0][0],s[1][0]
   if z[0][:-1]==z[1][:-1] and z[0][-1]!=z[1][-1]:
    profile.setdefault((z[0][-1],z[1][-1]),w)
    done.setdefault(z,w)
   if z[0][1:]==(2,0,0) and z[1][1:]==(2,0,2):
    print('target',z,w,flush=True);return w
  for x in [0,1]:
   r=tuple(tuple(sorted(set(tick(t,x)for t in a)))for a in s)
   if r in D or set(r[0])&set(r[1]):continue
   q.append(r);D[r]=w+str(x)
 print(len(D),len(q),len(done),profile)
 return done
if __name__=='__main__':search()
