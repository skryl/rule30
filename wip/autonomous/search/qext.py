from qpre import *
B=U[1][1]
def ext(i,n=60,R=100):
 A={}
 for z in range(R):
  y=B[i]|(r.getrandbits(512)<<42)
  for _ in range(6):y=M(y)
  for j in range(8):
   x=y%(1<<n)
   y=M(y)
   A.setdefault(x,set()).add(y%(1<<n))
 return A
def index(x):return B.index(x%(1<<42))
def oldtag(x):return x>>42
def show(A):
 for x in sorted(A,key=lambda z:(index(z),z)):
  print(index(x),format(x>>42,'06x'),'->',','.join(format(y>>42,'06x')for y in sorted(A[x]))[:130])
if __name__=='__main__':
 for n in (47,50,52,56,60,64):
  print(n)
  show(ext(0,n,400))
