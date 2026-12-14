from q4boundary import *
T=[set() for _ in range(8)]
for l in open('q4sink.txt'):
 r,t,x,d=map(int,l.split())
 T[(d-1)%8].add(x)
 assert ((d-1)%4)==t
def fixed(S,W=16):
 a=min(S);c=0
 for x in S:c|=a^x
 return ''.join('.'if c>>i&1 else str((a>>i)&1)for i in range(W))
def extended(x,x0,t=0):return (x<<x0)|fill(1-x0,x0,t)
def run(x,n,t=0):
 z=extended(x,n,t)
 for _ in range(n):z=z^((z>>1)|(z>>2))
 return z
def key(y,t):
 d=((y^fill(1,42,t))&-(y^fill(1,42,t))).bit_length()
 for k in (0,7,14,21,28):
  if d<k:continue
  for v in (0,1):
   if (y>>k)&65535 in T[t%4+4*v] and (y&((1<<k)-1))==fill(1,k,t):return k,v
def observe():
 for t,Z in enumerate(T):
  print(t,len(Z),fixed(Z),[hex(x)for x in sorted(Z)[:2]],'B',str(BB[t%4]))
if __name__=='__main__':observe()
