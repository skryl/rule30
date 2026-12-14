from speed101 import *
def phase(t,j):
 return (j+11*t)%101 # 10*11 =9 mod101
def profile(j,p=p,z=z,M=2200,win=128):
 W=p*((4*M+400)//p);h=p*((2*M+200)//p)
 g=z*((1<<W)-1)//((1<<p)-1)
 x=g^(1<<(h+j))
 v=[]
 for i in range(M):
  u=low(g^x)
  v.append((i,h-u,(x>>u)&((1<<win)-1)))
  x=E(x);g=E(g)
 return v
def info(j,M=2200):
 v=profile(j,M=M)
 print('input',j)
 for n in range(1,821):
  d=v[-1][1]-v[-1-n][1]
  if phase(n,-d):continue
  if all(v[-m][1]-v[-n-m][1]==d for m in range(1,100)):
   x=0
   for i in range(1,121):x|=v[-i][2]^v[-n-i][2]
   print(n,d,low(x))
   if low(x)>12:break
 for i,d,w in v[-8:]:
  print(i,d,phase(i,-d),w&65535)
if __name__=='__main__':
 for j in [4,26,94,1]:info(j,4800)
