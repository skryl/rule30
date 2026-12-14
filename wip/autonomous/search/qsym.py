from p9hiddencheck import vf,newstate
from qgraph import *
from watch_program import plan
U=[(33,(0x80073757,0x1397c353f)),
(42,(0x480073757,0x2b3397c353f,0xfc80073757,0x39b397c353f)),
(44,(0x8f397c353f,0x9c880073757,0xc8f397c353f,0xdc880073757)),
(45,WORDS),
(50,(0x33d450073757,0x16ce5997c353f,0x2dc8e24073757,0x15fc0c57c353f,0x3e3d450073757,0x364e5997c353f,0x3268e24073757,0x2b7c0c57c353f)),
(56,(0x366eb3397c353f,0xd490fc80073757,0x8d779b397c353f,0xffac0480073757,0x926eb3397c353f,0x4890fc80073757,0xa0779b397c353f,0x792c0480073757))]
def advance(X,cap):
 n,A=X
 return vf((0,1,1)*10,(n+12,tuple(blocks(1,y)for y in A)),cap)
def test(z,cap):
 w,X=U[z]
 R=[advance((w,(x,)),cap)for x in X]
 return min(n for n,A in R),all(n>=w and all(((y^X[(i+1)%len(X)])%(1<<w))==0 for y in A) for i,(n,A)in enumerate(R))
if __name__=='__main__':
 for z in range(len(U)):
  S=[]
  for cap in (4,6,8,12,16,24,32,48,64,128,256,512):
   n,u=test(z,cap)
   S.append((cap,n,u))
   if u:break
  print(z,S)
