exec(open('choose/try.py').read().split('for hops in')[0])
import random,numpy as np,sys
mask=(1<<64)-1
def out(x,m):
 t=evolve(BLOCK|(x<<28),14)
 for _ in range(m): t=drive(t,509,10)>>1
 return t&mask
random.seed(462)
N=512
m=29
states=np.array([out(x,m) for x in range(2*N)],dtype=np.uint64)
def cv(s):
 x=s.split()
 return x[0],int(x[2]),int(x[4]),int(x[6]),int(x[8])
def lit(s):
 mode,t,c,r,inv=cv(s)
 u=drive(states,c,t)
 a=u[0::2];b=u[1::2]
 if inv:a,b=b,a
 assert np.all((a&1)==0) and np.all((b&1)==1)
 counts=np.bincount((u&7).astype(int),minlength=8)
 q=np.count_nonzero(a&2)
 k=np.count_nonzero(b&4)
 if mode=='found':
  assert np.all((b&2)==0)
  return min(q,k,N-q,N-k),q,k,counts
 return 0,q,k,counts
def go(path):
 l=[]
 for s in open(path):
  if not s.startswith("found"):continue
  z=lit(s)
  if z[0]>0:l.append((s,z))
 l.sort(key=lambda p:(-p[1][0],cv(p[0])[1]))
 print('n',len(l))
 for s,z in l[:18]: print(s.strip(),z)
if __name__=='__main__':go(sys.argv[1])
