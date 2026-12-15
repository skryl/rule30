def hop(x):return x^(x>>1|x>>2)
def string(x,w):
 return ''.join('01'[(x>>i)&1] for i in range(w))
def investigate(m,periods=20):
 n=m+2
 B=(1<<n)-1; C=(1<<(n-1))-1
 N=2*periods+3
 base=((1<<(N*n))-1)//B
 z=base^(C<<((N-1)*n))
 for k in range(1,periods*n+1):
  base=hop(base);z=hop(z)
  if (base&B) in (1,1^C):
   if n<30 and k<=n*4:
    diff=base^z
    print(m,n,k,'base',string(base,n),'defect',' '.join(string(diff>>((N-1-i)*n),n) for i in range(0,2*k//n+2)))
   if (base^z)==(C+(C<<n))<<((N-2)*n):
    print('CANDIDATE',m,n,k)
for m in range(1,101):
 investigate(m,50)
