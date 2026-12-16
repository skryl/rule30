from parsecycle import *

def cuts(p,v):
 z=int(p[0]);x=z;t='';w=v
 for a in p:t+=w;x,w=sweep(x,w)
 T=next(t[:i]for i in range(1,len(t)+1)if t[:i]*(len(t)//i)==t);N=len(T);g=(T+T).index(sweep(z,T)[1]);D=[]
 for c in T:D.append((str(z),g%N));z,u=sweep(z,c);g+=len(u)
 C=[]
 for i in range(N):
  P='';h=i
  for _ in p:q,h=D[h];P+=str(q)
  if i==h:C.append((i,P,neutral(P)))
 return T,C
if __name__=='__main__':
 for name in sorted(glob.glob('del??.log')):
  for j,k,d,p,w in states(name):
   if d>1:continue
   t=block(j,p,w);u,c=cuts(*t)
   print(name,j,k,len(u),len(c),'neutral',sum(1 for i,p,x in c if x),'phases',len(set(p for i,p,x in c)))
   print([z for z in c if z[-1]][:6])
