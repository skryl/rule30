z=863665196630573900275863889223
def stock(r):return (z>>(r%101))&1
mask=(1<<24)-1
def inv(x,a,b,n=24):
 w=0
 for i in range(n):
  a,b=((x>>i)&1)^(a|b),a
  w|=a<<i
 return w
def step(x,A,k,n=24):
 return inv(x,stock(43-11*k)^A^(k<3),stock(44-11*k),n)
def ret(w,D=3000,n=24):
 x=y=w
 hi=-1
 out=[]
 for d in range(1,D+1):
  x=step(x,0,d,n)
  y=step(y,1,d,n)
  if d%2==1:
   l=min((((x^y)|(1<<n))&-((x^y)|(1<<n))).bit_length()-1,n)
   if l>hi:hi=l;out.append((d,l,x,y))
 return out
if __name__=='__main__':
 for s in ['011001010000','010000','0'*12,'1'*12]:
  print(s,ret(int(s[::-1],2),5000))
