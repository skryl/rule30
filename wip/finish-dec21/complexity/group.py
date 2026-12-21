from pair import *
up=((1,2,4,0,3),(1,2,4,3,0))
D=[x for x in permutations(ID) if join(*[x]*5)==ID and x!=ID]
def search():
 states={(ID,ID):''}
 for k in range(19):
  ss={};res={}
  for (a,b),w in states.items():
   if a==ID:res[b]=w
   for i in '01X':
    c=mul(a,up[i=='1']);d=mul(b,up[i!='0'])
    if (c,d)not in ss:ss[c,d]=w+i
  yield res
  states=ss
def inv(a):return tuple(a.index(i)for i in ID)
def strong(words):
 q=set(D).intersection(words)
 while q:
  h={join(a,b,inv(a),inv(b)):(a,b)for a,b in product(q,repeat=2) if inv(a)in q and inv(b)in q and join(a,b,inv(a),inv(b))in q}
  print(len(q),end=' ')
  if len(h)==len(q):return h
  q=set(h)
 return {}
if __name__=='__main__':
 for j,v in enumerate(search()):
  h=strong(v)
  print(j,'possible',len(h))
  if h:
   for x,(a,b)in sorted(h.items()):print(''.join(map(str,x)),v[x])
   break
def box():
 w=list(search())[10]
 q=sorted(set(D)&set(w))
 from itertools import combinations
 g=[(frozenset([a,b,inv(a),inv(b)]),join(a,b,inv(a),inv(b)),(a,b,inv(a),inv(b)))for a,b in product(q,repeat=2)if a!=b]
 for n in range(4,11):
  candidates=[]
  for s in combinations(q,n):
   if not any(p[2]==1 for p in s):continue
   t=set(s)
   ok={c:tup for h,c,tup in g if h<=t and c in t}
   if len(ok)==n:candidates.append((sum(w[c].count('X')for c in s),s,ok))
  if candidates:
   score,z,ok=min(candidates)
   z=sorted(z,key=lambda p:p[2]!=1)
   return [(w[p],p,tuple(z.index(a)for a in ok[p]))for p in z]
