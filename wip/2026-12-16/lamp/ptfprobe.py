from ptfifo import *
from drum_east_dual import MIDDLE
from itertools import combinations
Y=(*MIDDLE, int(json.load(open('fifo.json'))['later'],16))
D=(975945,977993)
def code2(t,j):
 generated=[]
 for i,y in enumerate(Y):
  z=ev(y,t) if t else y
  for q in S:
   z=ev(z<<19|q,13)
  generated.append(z)
def valid():
 for j in range(553,640):
  old=[y>>j&1 for y in Y]
  results=[]
  for y in Y:
   z=y^(1<<j)
   for q in S:z=ev(z<<19|q,13)
   results.append((z>>11)&1)
  if results==[0,1,0,1]or old in ([0,1,0,1],[1,0,1,0]):
   print(j,old,results)
if __name__=='__main__':valid()
