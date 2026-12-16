from ptqchange import *
from collections import Counter
W=153202;N=12;S=1097
def value(x):return (x>>N)&255
def turn(x,h=20,stages=3):
 for _ in range(stages):
  y=x<<19|W;h,path=best(y,h+19);x=ev(y,13)&((1<<h)-1)
 return x,h
def norm(j):return S|P[j]<<N
def lowGraph():
 maps=Counter();starting=[]
 for s in range(5):
  counts=Counter()
  for p in range(2048):
   x=p|P[s]<<N
   if ev(x<<19|W,8)>>22&1 != (s==4):continue
   y,h=turn(x)
   if h<20 or value(y)!=P[(s+3)%5] or y>>11&1: continue
   counts[y&2047]+=1;starting.append((s,x,y,h))
  print(s,len(counts),counts.most_common(5))
 return starting
if __name__=='__main__':
 a=lowGraph()
 for i in range(3):
  b=[(s,x,*turn(y,h))for s,x,y,h in a]
  a=[(s,x,y,h)for s,x,y,h in b if h>=20 and value(y)==P[(s+3*(i+2))%5] and not y>>11&1]
  print('pass',i,len(a),Counter(y&2047 for s,x,y,h in a).most_common(8))
 for j in range(5):
  x,h=norm(j),20
  print('width',j,end=' ')
  for i in range(25):
   x,h=turn(x,h,1);print(h,end=',')
  print('width',h,bin(x))

