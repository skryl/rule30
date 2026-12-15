from hidden import *
def bits(w):
 return sum((c=='2')<<i for i,c in enumerate(w)),sum((c!='0')<<i for i,c in enumerate(w))
def trits(c,n):
 A,Y=c
 return ''.join(str((A>>i&1)+(Y>>i&1)) for i in range(n))
def upper(c,n):
 A,Y=c
 V=A^(A>>1)^((A&1)<<(n-1))
 F=V&A
 B=Y&~A
 if B&~V:return
 g=((V&~A&~B)<<1)
 g=(g&((1<<n)-1))|(g>>n)
 if g&~V:return
 B|=g|(F&~((B>>1)|((B&1)<<(n-1))))
 F&=~B
 v=F
 while True:
  yield B|v,V
  if not v:break
  v=(v-1)&F
def search(w,limit=100000):
 n=len(w);q=bits(w)
 seen=set();stack=[];depth=0
 from collections import defaultdict
 G=defaultdict(list)
 def dfs(z,d):
  nonlocal depth
  if z in stack:
   return list(stack)+[z]
  if z in seen:return None
  seen.add(z);stack.append(z)
  if d>depth:depth=d
  for x in upper(z,n):
   G[z].append(x)
   if x not in seen or x in stack:
    r=dfs(x,d+1)
    if r:return r
  stack.pop()
  if len(seen)>limit:raise ValueError
  return None
 try:r=dfs(q,0)
 except (RuntimeError,ValueError):return -1,len(seen),depth,()
 return 1 if r else 0,len(seen),depth,r
if __name__=='__main__':
 for w in [U,W,U[:10]+'2'+U[11:],U[:13]+'2'+U[14:],U[:15]+'2'+U[16:]]:
  for words in [w,w+U]:
   a,b,d,z=search(words);print(words,a,b,d)
