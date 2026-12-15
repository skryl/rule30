C=0xf197f
N=20
D=0x5c100
def rot(x,N):return (x>>1)|((x&1)<<(N-1))
def children(a,b,N):
 L=(1<<N)-1
 if b & ~(a ^ rot(b,N)): return
 fixed=b & L
 value=(a^rot(b,N))&~fixed & L
 next1=((value<<1)&L)|(value>>(N-1))
 if next1 & ~(value|fixed):return
 value|=next1
 if value & b & rot(value,N):return
 next1=((value<<1)&L)|(value>>(N-1))
 fixed&=~(value|rot(value,N)|next1)
 m=fixed
 while True:
  c=m|value
  if not c & ~(b ^ rot(c,N)): yield c
  if not m: return
  m=(m-1)&fixed
A=((1<<N)-1)^C
B={}
for b in range(1<<N):
 if (b^D)&A:continue
 if not b & ~(C ^ rot(b,N)):B[b]=list(children(C,b,N))
if __name__=='__main__':
 import collections as co
 print(len(B),'b',sum(bool(k) for k in B.values()),sum(map(len,B.values())),co.Counter(map(len,B.values())).most_common(20))
 def rec(z,a,b):
  d=0;n=1
  if z>250:return 0,1
  for c in children(a,b,N):
   e,m=rec(z+1,b,c)
   d=max(d,e+1);n+=m
  return d,n
 print(co.Counter((rec(0,C,b) for b in B if B[b])).most_common(40))
