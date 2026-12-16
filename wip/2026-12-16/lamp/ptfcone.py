from ptfprobe import *
def results(ys,k,d):
 out=[]
 for y in ys:
  z=y^(1<<d)
  for q in S[k:]:z=ev(z<<19|q,13)
  out.append(z%(1<<20))
 return out
def turns():
 zs=Y
 for k,q in enumerate(S):
  d=min(first(zs[i]^zs[i+1])for i in [0,2]);ds=[first(zs[i]^zs[j])for i,j in [(0,1),(2,3),(0,2),(1,3)]]
  bits=[z>>d&1 for z in zs]
  if k>=48 and bits==[1,0,1,0] and results(zs,k,d)==[975945,977993]*2:
   print(k,d,ds,'max',d-7*(131-k))
  zs=tuple(ev(z<<19|q,13)for z in zs)
if __name__=='__main__':turns()
