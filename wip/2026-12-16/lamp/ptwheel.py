from ptstable import *
def orbit(start=750,w=1100):
 z=norm(0)|random.Random(41).getrandbits(7*start+w+300)<<20
 for r in range(start): z=ev(z<<19|W,13)
 for i in range(20):
  yield z&((1<<w)-1);z=ev(z<<19|W,13)
def force(x,w,turns=20):
 out=[]
 for i in range(turns):
  y=x<<19|W;w,s=best(y,w+19);x=ev(y,13)&((1<<w)-1);out.append((w,s))
 return w,x,out
if __name__=='__main__':
 a=list(orbit())
 for x0,x1 in [(0,4),(0,5),(0,10),(0,15)]:
  print(x0,x1,first(a[x0]^a[x1]))
 for t,lo,hi in [(5,20,220),(10,225,510),(20,520,950)]:
  valid=[]
  for w in range(lo,hi):
   k,z,b=force(a[0],w,t)
   if k>=w and (z^a[0])&((1<<w)-1)==0:valid.append(w)
  print(t,len(valid),valid[:12],valid[-12:])
  if valid:print(force(a[0],valid[0],t)[2])

