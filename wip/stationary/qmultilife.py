from qmulti_validate import *
def lifespan(n,c,q,m,V,T=5000):
 x=V[0];A=min((v^x)&-(v^x)for v in V if v!=x)
 for t in range(T*n):
  a=(c>>(t%n))&1;b=(q>>(t%n))&1
  if not a and (x&1)!=b:return t//n
  if t%n==0 and (x&A)!=(V[t//n%m]&A):return -(t//n)
  x=((x<<1)|a)^(x|x>>1)
 return T
if __name__=='__main__':
 for n,c,q,m,V in data('qmultix.log'):
  if n>24:break
  print(n,c,lifespan(n,c,q,m,V,700))
