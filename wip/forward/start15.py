from states15 import *
T=((0,0,2),(0,2,0),(2,2,1),(2,0,2))
def possible(a,b,n):
 start=((0,0,0),)*4
 d={start:''}
 for i in range(n):
  r={}
  for s,w in d.items():
   for x in ([0]if i in(a,b)else[0,1]):
    t=tuple(tick(q,int(u&1)if i==a else u>>1 if i==b else x)for u,q in enumerate(s))
    r.setdefault(t,w+str(x))
  d=r
 return d.get(T)
w=possible(12,32,40)
print(w)
for j in range(1,10):print(j,possible(0,j,j+8))
