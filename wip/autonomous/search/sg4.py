from sv import *
def counts(R,X):
 t,n,c,k,p,z,b=R
 U=[]
 for x in X:
  x=preload(x,t)
  y=run(x,(n,c,k,p,z))
  if y==None:return None
  U.append(y)
 return U
if __name__=='__main__':
 P=[randoms(i,9,'pair')for i in range(2)]
 for line in open('sg3.dat'):
  R=tuple(map(int,line.split()))
  A,B=(counts(R,X)for X in P)
  if not A or not B:continue
  for d in range(4):
   c,d1=stats(A),stats(B)
   if d and c[0]>58 and d1[0]>58:print(R,d,c,d1,flush=True)
   A=[preload(x,4)for x in A];B=[preload(x,4)for x in B]
