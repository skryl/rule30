def H(x):return x^(x>>1|x>>2)
def period(x):
 t=1;y=H(x)
 while x!=y:t+=1;y=H(y)
 return t
def object(x):return x%4 if not x&1 else 1
def code(x,t=100):
 k=0
 for i in range(t):k=k*3+object(x);x=H(x)
 return k
def partitions(n):
 T=[tuple(object(x) for x in (a,))for a in range(1<<n)]
 I=list(map(object,range(1<<n)))
 Y=list(map(H,range(1<<n)))
 k=len(set(I))
 for t in range(1,2**n+1):
  M={}
  for x in range(1<<n):
   z=object(x),I[Y[x]]
   if z not in M:M[z]=len(M)
   I[x]=M[z]
  if len(M)==k:break
  k=len(M)
 return k,t
if __name__=='__main__':
 for n in range(1,20):
  I=list(map(object,range(1<<n)))
  Y=list(map(H,range(1<<n)))
  k=len(set(I))
  J=[]
  for t in range(1,2**n+1):
   M={};J=[]
   for x in range(1<<n):
    z=object(x),I[Y[x]]
    if z not in M:M[z]=len(M)
    J.append(M[z])
   I=J
   if len(M)==k:break
   k=len(M)
  print(n,k,t,flush=True)
  if k<1<<n:
   for j in range(1<<n):
    if I.count(j)>1:
     z=[x for x,y in enumerate(I)if y==j]
     print(z[:4]);break
