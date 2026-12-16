from ptbits import *
from drum_east_dual import INITIAL
import json
K=json.load(open('pttwin3.json'))
CLOSE=[197888,315659,147168,323610]
S=K+CLOSE
def code(a,b):
 return INITIAL^(a<<221)^((1-b)<<231)
def mark(a,b):return 2*a+1-b
def runmarks():
 m=dict(S=S,right=hex(X[3]%2**640),later=hex(adv(X[3],640,R)[1]%2**640))
 for a in range(2):
  for b in range(2):
   i=mark(a,b);x=X[i]
   w,y,p=force(code(a,b),650,165)
   assert w>=640 and first(y^x)>=640,(i,w,first(y^x))
   m['load'+str(i)]=p
   w,y,p=force(x,640,20)
   assert w>=640 and first(y^x)>=640,(i,w,first(y^x))
   m['round'+str(i)]=p
   w,z,p=adv(x,640,R)
   assert w>=640 and z%2**20==975945+2048*a
   m['first'+str(i)]=p
   w,g,p=adv(z,640,S)
   assert w>=20 and g%2**20==975945+2048*b,(i,w,g%2**20)
   m['next'+str(i)]=p
   print('gate',i,a,b,w,g%2**20)
   for j in [11,556]:
    w,G,p=adv(z^(1<<j),640,S)
    print('flip',j,w,G%2**20)
    m['flip'+str(i)+'_'+str(j)]=p
 json.dump(m,open('fifo.json','w'))
if __name__=='__main__':runmarks()
