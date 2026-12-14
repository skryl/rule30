from qwide import *
def cond(R,i,rounds=0,C=32):
 src,dst,n,code,k,p,d,F=R
 a,A=U[src];b,B=U[dst]
 for cap in range(2,C+1):
  X=(a,(A[i],))
  if rounds:
   X=vf((0,1,1)*(rounds*10),(a+12*rounds,(blocks(rounds,A[i]),)),cap)
  m,Y=vf(tuple(code>>j&1 for j in range(n)),X,cap)
  if not m or (not k and any(not z&1 for z in Y)):continue
  X=m+k+12*d,tuple(blocks(d,p|(z<<k)) for z in Y)
  Z=vf((0,1,1)*(d*10),X,cap)
  if Z[0]>=b and all(z%(1<<b)==B[((F>>(3*i))+d)%len(B)]for z in Z[1]):
   return cap
 return 999
if __name__=='__main__':
 for pre in (0,4):
  for R in load('qperm11.log'):
   if pre==0 and R[2]!=47:continue
   if pre and not all(verifyR(R,40,4)):continue
   print(pre,R,[cond(R,i,pre,32)for i in range(4)],flush=True)
