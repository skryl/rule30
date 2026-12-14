import sys
def test(n,c,q,m,x,W):
 M=(1<<W)-1;H=1<<(W-1)
 U=[{a&M}for a in x]
 for j in range(80):
  Z=U
  for t in range(n):
   a=(c>>t)&1;b=(q>>t)&1
   Y=[]
   for S in Z:
    if not a and any(x&1!=b for x in S):return
    V=set()
    for x in S:
     y=((2*x+a)^(x|x>>1))&M;V.add(y)
     if not x&H:V.add(y^H)
    Y.append(V)
   Z=Y
   if sum(map(len,Y))>2500:return
  Z=Z[-1:]+Z[:-1]
  V=[S|Y for S,Y in zip(U,Z)]
  if len(set.union(*V))<sum(map(len,V)):return
  if V==U:return U
  U=V
def data(file):
 for line in open(file):
  a=line.split();n,c,q,m,d=map(int,a[:5])
  yield n,c,q,m,[int(x,16)for x in a[5:]]
if __name__=='__main__':
 for n,c,q,m,x in data(sys.argv[1]):
  for W in (12,14,16,18,20,22,24):
   S=test(n,c,q,m,x,W)
   if S:
    print('HIT',n,c,q,m,W,list(map(len,S)),flush=True);break
