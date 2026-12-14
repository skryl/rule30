from front101 import *
def flow101(j=4,N=1640):
 W=p*((4*N+400)//p);h=p*((2*N+200)//p)
 g=z*((1<<W)-1)//((1<<p)-1)
 x=g^(1<<(h+j));a=[]
 for i in range(N):
  d=h-low(x^g)
  a.append((i,d,x))
  x=E(x);g=E(g)
 return h,a
def step(r,q,pin,B=16):
 while len(q)<B:q=q|{v+(1<<r)for v in q};r+=1
 bits=(1<<r)-1
 v={(E((x<<2)|pin)&bits)for x in q}
 y=next(iter(v));z=0
 for x in v:z|=y^x
 l=low(z)if z else r
 return r-l,{x>>l for x in v},2-l
def test(j=4,start=0,N=1640,B=16,top=60,debug=0):
 h,a=flow101(j,N+1)
 d=a[start][1]-top
 r=0;q={0};prev=[];maxs=0
 for i,L,x in a[start:]:
  if d>L+64:return False,i,d-L,0,0
  u=(x>>(h-d-2))&3
  prev.append((r,q,L-d))
  if i>=N-41 and debug:
   print(i%41,L,d,L-d,r,len(q))
  maxs=max(maxs,len(q))
  if i>=start+41 and prev[-1]==prev[-42] and a[i][1]==a[i-41][1]+47 and not (((x>>(h-d))^(a[i-41][2]>>(h-d+47)))&((1<<(max(0,L-d)))-1)):return True,i,L-d,r,maxs
  r,q,delta=step(r,q,u,B);d+=delta
 return None,N,a[-1][1]-d,r,maxs
if __name__=='__main__':
 for s in [0,500,820,1025]:
  for b in [4,8,12,16,24,32,48,64,80,128,192,256]:
   print(s,b,test(start=s,B=b),flush=True)
