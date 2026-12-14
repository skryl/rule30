from qext import *
def cycles(n=56):
 A=ext(0,n,300)
 D={x:next(iter(A[x])) for x in A if len(A[x])==1}
 while D:
  v=next(iter(D));Y=[]
  while v in D:
   Y.append(v);v=D.pop(v)
  if v in Y:
   Y=Y[Y.index(v):]
   k=next((k for k,z in enumerate(Y)if index(z)==0),0)
   yield Y[k:]+Y[:k]
def solve(C,radius=47,cap=32):
 D=[radius]*len(C)
 for _ in range(400):
  changed=False
  for i,x in enumerate(C):
   w,Y=advance((D[i],(x%(1<<D[i]),)),cap)
   j=(i+1)%len(C)
   if w<D[j] or any((y^C[j])%(1<<D[j]) for y in Y):
    D[i]+=1
    if D[i]>max(v.bit_length()for v in C):return None
    changed=True
  if not changed:return D
 return None
if __name__=='__main__':
 for cap in (8,12,20,32,64):
  print('cap',cap)
  for C in cycles():
   print([hex(v>>42)for v in C],solve(C,47,cap))
