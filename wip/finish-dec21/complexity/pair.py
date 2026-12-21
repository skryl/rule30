from itertools import permutations,product
from collections import deque
ID=tuple(range(5))
def mul(a,b):return tuple(b[i] for i in a)
def join(*ps):
 x=ID
 for y in ps:x=mul(x,y)
 return x
H=[p for p in permutations(ID) if p!=ID and mul(p,p)==ID and sum(i==p[i]for i in ID)==1]
T=[p for p in permutations(ID) if p!=ID and mul(p,p)==ID and sum(i==p[i]for i in ID)==3]
U=[(x,y,mul(x,y)) for x,y in product(H,repeat=2)if mul(x,y) in H]
def test():
 print(len(U))
 count=0
 good=[(a,b)for a,b in product(U,repeat=2) if join(a[0],b[0],a[1],b[1],a[2],b[2])in H]
 print('available',len(good),good[:1])
 one=[(a,b)for a,b in product(H+T,repeat=2)if join(a,b,a,b) in H]
 print('4 calls',len(one),one[:2])
def pin():
 up=((1,2,4,0,3),(1,2,4,3,0))
 states={(ID,ID):''};valid=[]
 for k in range(19):
  ss={};res={}
  for (a,b),w in states.items():
   if a==ID and b in H:res[b]=w
   for i in '01X':
    c=mul(a,up[i=='1']);d=mul(b,up[i!='0'])
    if (c,d)not in ss:ss[c,d]=w+i
  print(k,len(ss),len(res),min([s for s in res.values()]or['-']))
  valid.append(res)
  states=ss
 return valid
if __name__=='__main__':test();pin()
def good(a,b):return join(a[0],b[0],a[1],b[1],a[2],b[2])
def complete(S):
 while True:
  cand={good(a,b):(a,b)for a,b in product(U,repeat=2) if good(a,b) in S and all(x in S for x in a+b)}
  if len(cand)==len(S):return cand
  S=cand
