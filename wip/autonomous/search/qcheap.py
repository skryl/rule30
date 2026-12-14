from qverify import *
from qclose import extract
def choose(R,i):
 src,dst,n,code,k,p,d,F=R
 a,A=U[src];b,B=U[dst]
 best=(9999999,)
 for cap in range(2,33):
  m,Y=vf(tuple(code>>j&1 for j in range(n)),(a,(A[i],)),cap)
  if not m or (not k and any(not z&1 for z in Y)):continue
  X=m+k+12*d,tuple(blocks(d,p|(z<<k)) for z in Y)
  Z=vf((0,1,1)*(d*10),X,cap)
  if Z[0]>=b and all(z%(1<<b)==B[((F>>(3*i))+d)%len(B)]for z in Z[1]):
   best=(cap,n,d,m,len(Y),Z[0],len(Z[1]));break
 return best
if __name__=='__main__':
 for x,(R,F) in extract('qproof11d.log').items():
  print(x,F,[choose(R,i)for i in range(4)],flush=True)
