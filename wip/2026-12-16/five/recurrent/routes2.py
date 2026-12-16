from routes import *
from sys import argv
D,B,g=graph(argv[1])
def path(r,x):
 w=(0,);k=len(x)
 P=[];X=[];first=0
 for i in range(k-1):
  for p,u,f in edge(w):
   if txt(canon(u))!=x[i+1] or f not in (r,1):continue
   X.append(txt(tuple((v+p)%5 for v in w)))
   if f!=1:first=i
   P.append(p);w=u
   break
  else:raise ValueError((i,txt(w),x[i+1]))
 P.append((P[0]-w[0])%5)
 return P[1:],X,first
from fgraph import done
for r,(k,x) in routes(D,B,g,[2,3,4,5,6,Fraction(1,5)]):
 p,w,j=path(r,x)
 print(r,k-1,txt(p),w[0],j)
 m=5 if r<1 else 1
 q,z=done(p,(4,)*m)
 print(txt(q),txt(z))
 print('ambient',[(n,txt(done(p,(4,)*n)[0]),txt(done(p,(4,)*n)[1])[:40]) for n in range(5)] if r<1 else '')
