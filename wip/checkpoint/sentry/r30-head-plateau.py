C=0xf197f;M=(1<<20)-1;D=0x5c100
B=0x6abf1de4%(1<<28)
A={1,2,6,9,10,14}
def tick(x,c):return ((x<<1)|c)^(x|(x>>1))
def pass20(x):
 h=0
 for t in range(20):
  h|=(x&1)<<t
  x=tick(x,(C>>t)&1)
 return x,h,(h^D)&(M^C)
def wake(x,T=1000):
 x=(x<<28)|B;clock=958
 y=[]
 for t in range(T):
  if t%20==0:y.append(hex(x&((1<<36)-1)))
  c=(clock>>(t%10))&1
  if not c and x&1:return t,y
  x=tick(x,c)
 return -1,y
def local(x,n,m=4,trace=False):
 h=0
 for t in range(20):
  if not n:return None
  h|=(x&1)<<t
  last=(x>>(n-1))&1
  n-=1-last
  x=tick(x,(C>>t)&1) & ((1<<n)-1)
  if (h^D)&(M^C)&((1<<(t+1))-1):
   return -1 if not trace else ('bad',t)
 if n<m:return None
 return x%(1<<m) if not trace else (h,x%(1<<m))
def divide(x,n,l,m=4):
 y=local(x,n,m)
 if y is not None:
  yield x,n,y
  return
 if n<l:
  yield from divide(x,n+1,l,m)
  yield from divide(x+(1<<n),n+1,l,m)
if __name__=='__main__':
 import collections as q,random as r
 for s in sorted(A):
  g=list(divide(s,4,24));print(s,len(g),q.Counter(y for x,n,y in g))
  if s==9:
   z=q.Counter((n,local(x,n,trace=True)) for x,n,y in g if y==-1); print(z)
   print([(x,n,y) for x,n,y in g if y==-1][:10])
   g=[(x,n) for x,n,y in g if y==-1]
   z=q.Counter(wake(x+(r.getrandbits(100)<<n))[0] for x,n in r.choices(g,k=10000));print(z.most_common(20),len(z))
