from collections import Counter,defaultdict
def H(x):return x^(x>>1|x>>2)
def obj(x):return x%4 if not x&1 else 1
def compatible(x,y):return obj(x)==obj(y) and H(x)%2==H(y)%2
def test(m):
 n=1<<m
 a=[x for x in range(n)]
 E=defaultdict(set);R=defaultdict(set);D=defaultdict(set)
 for x in a:
  for y in a:
   if not compatible(x,y):continue
   v=x,y
   for i in range(4):
    z=H(x+i*n)%n
    for j in range(4):
     w=H(y+j*n)%n
     if compatible(z,w):
      E[v].add((z,w));R[z,w].add(v)
 active=set(E)|set(R)
 while True:
  todel={v for v in active if not E[v]&active or not R[v]&active}
  if not todel:break
  active-=todel
 from sc import report;report(active,E)
 C=Counter((x&7,y&7) for x,y in active if ((x^y)&2))
 print(m,len(E),len(active),sum(C.values()),C)
 U={(x,y)for x,y in active if x%4==3 and y%4==1}
 closure=U.copy()
 for i in range(20):
  if any(x&2==0 for x,y in closure):
   print('counter forward',i,next(v for v in closure if v[0]&2==0))
   break
  closure={v2 for v in closure for v2 in E[v]&active}-U
 closure=U.copy()
 for i in range(20):
  if any(x&2==0 for x,y in closure):
   print('counter backward',i,next(v for v in closure if v[0]&2==0))
   break
  closure={v2 for v in closure for v2 in R[v]&active}-U
 print('lowest discrepancy words',sorted(U)[:10])
if __name__=='__main__':
 for m in range(3,9):test(m)
