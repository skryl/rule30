from math import gcd
def rotate(x,p):return (x>>1)|((x&1)<<(p-1))
def ring(p,a):
 x=[];z=a;b=0
 while True:
  x.append(b)
  a,b=rotate(b,p)^(a|b),a
  if a==z and b==0:break
 Y=[x[-i] for i in range(len(x))];return len(x),sum((s&1)<<i for i,s in enumerate(Y)),Y
def rot(x,n,r):
 k=r%n
 return ((x|(x<<n))>>k)&((1<<n)-1)
def step(x,n):return x^((rot(x,n,1))|(rot(x,n,2)))
def H(x,n):return rot(step(x,n),n,-2)
def info(p,a):
 n,x,Y=ring(p,a);g=[j for j,v in enumerate(Y)if v==0]
 q=1;y=step(x,n)
 while y!=x:y=step(y,n);q+=1
 assert all((H(x,n)>>i&1)==(Y[i]>>1&1)for i in range(n))
 print('H',p,'N',n,'G',q,'guards',g[:20],'word',hex(x)[:72])
 print('H rotations',[i for i in range(n)if rot(x,n,i)==H(x,n)],'G', [i for i in range(n)if rot(x,n,i)==step(x,n)])
 return n,x,Y
if __name__=='__main__':
 for p,a in [(3,3),(4,3),(5,3),(5,5),(6,5),(8,9),(8,53),(9,45)]:info(p,a)
