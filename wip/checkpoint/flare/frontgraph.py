from tdrift import *
def get(L):
 for n,l,v,a in parse():
  if l==L:
   y=row(a,0);vel=next(k for k in range(L) if cut(y,k,L)==row(a,1))
   return y,vel
 raise ValueError
def sim(L,phase,z,N,W=29):
 y,v=get(L)
 p=phase
 x=z
 k=2*N+2
 r=stretch(cut(y,(p-k)%L,L),L,k)
 u=stretch(cut(y,(p-k)%L,L),L,2*k+W)
 h=(u>>k&1)^1
 a=r|((h|(z<<1))<<k)
 mask=(1<<(k+W))-1
 for t in range(N):
  q=(a^u)&mask
  j=(q&-q).bit_length()-1
  i=j+t-k
  yield t,i,(p+i+t*v)%L,a>>j&((1<<W)-1)
  a,u=H(a),H(u)
def examples(L,n,T):
 rng=Random(4131);seen=set()
 for ph in range(L):
  for z in [rng.randrange(1<<32)for _ in range(n)]:
   tr=list(sim(L,ph,z,T))
   speed=round((tr[-1][1]-tr[T//2][1])*2/T,2)
   if speed in seen:continue
   seen.add(speed)
   print('speed',speed,'phase',ph,hex(z),'max',max(q[1] for q in tr),'final',tr[-1][1])
   print('early', [q[1]for q in tr[:60]])
   print('phase', [q[2]for q in tr[-40:]])
   print('head', [hex(q[3]&1023)for q in tr[-24:]])
   if len(seen)>12:return
if __name__=='__main__':
 import sys
 examples(*map(int,sys.argv[1:]))
