from ptwheel2 import *
from pttree import ranks,rd,options3,move,streams,edge2
from ptfprobe import Y as Y0
def after(z,n=15,flip=None):
 for j in range(n):
  y=z<<19|W
  if j==6:
   lamp=ev(y,8)>>22&1
   y=ev(y,8)^((flip or 0)<<22);z=ev(y,5)
  else:z=ev(y,13)
 return z,lamp
def roles(n=15):
 return tuple(after(y,n,f)[0]for f in range(2)for y in Y0)
def collect(xs,n=700):
 cs=[streams(x,n)for x in xs]
 print('low',[hex(x%(1<<20))for x in xs])
 for i,x in enumerate(xs):
  print(i,'first',[first(x^y)for y in xs[:i]],'D',[edge2(cs[i],c)for c in cs[:i]])
if __name__=='__main__':
 print('lamps',[after(y)[1]for y in Y0])
 collect(roles())
