from ptsecond import *
from functools import lru_cache
X=X[:3]
K=second(0)
FINAL=[382326,210383,193907,323610]
S=K+FINAL
TURN=165
IW=650
WID=640
def start(a,b):return init^(a<<221)^(b<<518)
def check():
 print('sizes',len(K),len(S),len(R))
 for a in range(2):
  for b in range(2):
   h,y,p=force(start(a,b),IW,TURN)
   i=2*a+(b if not a else 0)
   print('prime',a,b,h,first(y^X[i]))
 for i,x in enumerate(X):
  print('stable',i,force(x,WID,20)[0],first(force(x,WID,20)[1]^x))
  h,y,p=adv(x,WID,R)
  print('first',i,h,y%(1<<20))
  e,z,g=adv(y,h,S)
  print('second',i,e,z%(1<<20))
  for j in (0,1,11,12,19):
   f,u,c=adv(y^(1<<j),h,S)
   print(j,f,u%(1<<20),end=';')
  print()
def raw(a,b,m=0):
 t=TURN+60*m
 west=strip(tuple([W]*t+R+S))
 row=Row(west+format(start(a,b)%2**IW,'0%db'%IW)[::-1],-12-len(west))
 first=t+45; second=first+len(S)
 i=13*first; j=-1-6*first
 T=13*second; J=-1-6*second
 launch=(i-432,j+411)
 wins=[(*launch,1),(i,j-11,20),(T,J-11,20)]
 def observe(f=None):
  n,w=sample(row,wins,flip=f)
  return [int(u[::-1],2)for u in w]
 print('raw',a,b,observe(),'launchflip',observe(launch),'pinflip',observe((i,j)))
 return row
if __name__=='__main__':
 check()
 for a in range(2):
  for b in range(2):raw(a,b)
