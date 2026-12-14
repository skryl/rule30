from q4counter import *
def trials(t,N,rep):
 b=fill(-2*N,2*N+1,t)
 out=fill(-N,N+42,t+N)
 return [[((x|(random.getrandbits(N+64)<<16))<<(2*N+1))|b for x in list(T[t+4*v])[:rep]for _ in range(2)]for v in(0,1)],out
def test(w,N,r,out,tn):
 z=w^r
 for i in range(N):z^=(z>>1)|(z>>2)
 k=((z^out)&-(z^out)).bit_length()-1
 for d in (-28,-21,-14,-7,0,7,14):
  if k<=N+d:continue
  for v in(0,1):
   if (z>>(N+d+1))&65535 in T[tn%4+4*v]:return d,v
 return None
def evaluate(t,N=96):
 A,out=trials(t,N,6)
 def result(r,v):
  Y=[test(z,N,r<<(2*N-21),out,t+N)for z in A[v]]
  return next(iter(set(Y)))if len(set(Y))==1 else '+'
 for j in range(-20,15):
  r=1<<(j+21)
  Y=[result(r,v)for v in(0,1)]
  if any(isinstance(a,tuple)and a[0]!=0 for a in Y):print(t,j,Y)
if __name__=='__main__':
 for t in range(4):evaluate(t)
