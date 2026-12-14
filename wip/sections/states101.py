from guard101 import *
def states101(j=4,start=500,N=1640,B=16,top=60):
 h,a=flow101(j,N+1)
 d=a[start][1]-top
 r=0;q={0};prev=[]
 for i,L,x in a[start:]:
  u=(x>>(h-d-2))&3
  prev.append((i,L,d,r,q,x,h))
  r,q,delta=step(r,q,u,B);d+=delta
 return prev
def sig(w,k):return (w>>k)&3
def cap(i,L,d,r,q,x,h):
 return i%41,phase(i,-L),L-d,(x>>(h-L))&((1<<(L-d))-1),r,len(q)
def ground(j,n):
 return (z*((1<<(p*(n//p+3)))-1)//((1<<p)-1)>>(j%p))&((1<<n)-1)
def leadrow(t=41*34):
 H=states101(N=t)
 assert all(cap(*i)==cap(*j)for i,j in zip(H[-82:-41],H[-41:]))
 for v in H[-41:]:
  i,L,d,r,q,x,h=v
  delta=min(L-e[1] for e in H if e[0]<i)
  if delta>=2:
   ph=phase(i,-L)
   print('valid',delta,*cap(*v),bits((x>>(h-L))&((1<<(L-d))-1),L-d))
if __name__=='__main__':leadrow()
