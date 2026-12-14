from rightstep import *
p,z,r,q=setup()
def sample(p,z,M=2600):
 W=p*((4*M+400)//p);h=p*((2*M+200)//p)
 g=z*((1<<W)-1)//((1<<p)-1)
 base=g
 for i in range(M):g=E(g)
 for j in range(p):
  x=base^(1<<(h+j))
  d=[]
  for i in range(M):
   x=E(x)
  u=low(g^x)
  yield h+j-u, (x>>u)&((1<<20)-1)
def summarize():
 V=list(sample(p,z))
 print('interval',min(V),max(V))
 print('rates',Counter(v//40 for v,k in V))
 print(V[:25])
if __name__=='__main__':summarize()
