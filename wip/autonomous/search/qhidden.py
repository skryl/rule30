from qextmin import *
from watch_duet import SEGMENTS
def forms():
 C=[0x3b83,0x38ef,0x414,0x2925,0x3d4b,0x1a1b,0x3ea4,0x89d,0x1e4b,0xd9b,0x3524,0x235d,0x3feb,0x249b,0x1224,0x281d]
 D=[50,50,47,48,53,54,52,52,54,56,55,51,56,52,52,54]
 V=[((w<<42)|B[i%4])%(1<<D[i]) for i,w in enumerate(C)]
 return D,V
D,V=forms()
def rotate(i,n=1):return (i//4*4+(i+n)%4) if i<8 else 8+(i+n)%8
def tag(x):
 for i,v in enumerate(V):
  if x%(1<<D[i])==v:return i
 return None
def run(x,R):
 n,code,k,p,d=R[:5]
 for j in range(n):
  c=code>>j&1
  if not c and x&1:return None
  x=tick(c,x)
 x=x<<k|p
 if not x&1:return None
 return preload(x,d)
S=(50,772269325926367,0,0,7)
A=(50,976228571394015,0,0,6)
E=(44,8690863988089,0,0,6)
def pipe(R,i,cap=32,dmax=14):
 x=V[i]
 n,code,k,p,d=R[:5]
 m,Y=vf(tuple(code>>j&1 for j in range(n)),(D[i],(x,)),cap)
 if not m or (not k and any(not z&1 for z in Y)):return []
 Z=m+k,tuple(p|(z<<k)for z in Y)
 S=[]
 for t in range(1,dmax+1):
  Z=advance(Z,cap)
  if not Z[0]:return []
  U=set(tag(x)if tag(x)!=None and Z[0]>=D[tag(x)] else None for x in Z[1])
  if None not in U:return [(t,sorted(U))]
 return []
def action(R):
 print(R)
 for i in range(16):
  W=set()
  for j in range(30):
   y=run(V[i]|(r.getrandbits(180)<<D[i]),R)
   if y==None:W.add(None);continue
   W.add(rotate(tag(preload(y,10)),-10)if tag(preload(y,10))!=None else -1)
  print(i,W,pipe(R,i))
if __name__=='__main__':
 for R in (S,A,E):action(R)
