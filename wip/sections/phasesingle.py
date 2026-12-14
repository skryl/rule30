z=863665196630573900275863889223
def S(q):return (z>>(q%101))&1
def sw(q,n): return sum(S(q+i)<<i for i in range(n))
def E(x):return x^((x>>1)|(x>>2))
def trial(q,tmax=100):
 n=2*tmax+20; x=sw(q-n,2*n)^(1<<n)
 for t in range(tmax+1):
  y=sw(q-n+11*t,2*n-2*t)
  m=x^y
  j=(m&-m).bit_length()-1
  if (q+j-n+11*t)%101==93 and (x>>j)&3==2:
   return t,j-n,j-n+9*(t//10)
  x=E(x)
if __name__=='__main__':
 for q in range(101):
  v=trial(q)
  if v:print(q,S(q),v)
