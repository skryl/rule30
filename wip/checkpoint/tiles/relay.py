def H(x):return x^(x>>1|x>>2)
def O(x):return ((x&1)<<1)|((x>>1)&~x&1)
def T(x,u,n):return H((x&((1<<n)-1))|((2 if u==1 else 1 if u==2 else 0)<<n))&((1<<n)-1)
def ns(n):
 M=(1<<n)-1
 def G(x):return H(x|((x&3)<<n))&M
 from collections import defaultdict
 cyclic=[]
 seen=set()
 for x in range(M+1):
  if x in seen:continue
  path=[]
  while x not in seen:
   path.append(x);seen.add(x);x=G(x)
  if x in path:cyclic.append(tuple(path[path.index(x):]))
 pairs=defaultdict(list)
 for w in cyclic:
  for i,x in enumerate(w):
   stream=tuple(map(O,w[i:]+w[:i]))
   p=next(d for d in range(1,len(w)+1) if len(w)%d==0 and stream[:d]*(len(w)//d)==stream)
   pairs[stream[:p]].append(x)
 for u,Q in pairs.items():
  if len(Q)>1:yield u,Q
if __name__=='__main__':
 for n in range(2,26):
  ps=list(ns(n))
  print(n,len(ps),sum(len(q) for _,q in ps),[(len(u),[hex(x) for x in q[:3]]) for u,q in ps[:2]],flush=True)
