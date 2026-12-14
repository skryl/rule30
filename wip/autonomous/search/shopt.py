from skeep import *
def hs(X,c):
 m,A=vf((1,),X,c)
 return m-1,tuple(set(x>>1 for x in A))
def walk(i,n,c):
 a,word=PRE[i];X=(a,(word,));H=[]
 for t in range(n+1):
  if X[0]<2 or len(set(key(x)for x in X[1]))>1:return False,t
  H.append(key(X[1][0]))
  X=hs(X,c)
 return True,len(X[1]),X[0],H[-1]
for i,n in [(4,34),(5,34),(0,34),(1,39),(3,39)]:
 print(i,n,[walk(i,n,c) for c in (1,2,3,4,5,6,8)])
