exec(open('qstat-shore-wallinfo.py').read().rsplit('if __name__',1)[0])
from collections import Counter
from random import Random

def prep(key='21212121311022102210221023',k=5):
 W,n,at=info(key,k);T=len(key)//2
 m=400
 while m>=0 and at(0,m)==W>>((left_i(key,k)-m)%n)&1:m-=1
 X=sum(at(0,j)<<(m-j)for j in range(m+1));W=rot(W,n,left_i(key,k)-m)
 xprep=W
 print('prep',m+1,hex(X),hex(W),flush=True)
 return W,n,m+1,X,T
@lru_cache(None)
def left_i(a,k):return left([(int(x),int(y))for x,y in zip(a[::2],a[1::2])],k,False)[0]
def spread(x,n,length,offset):
 z=rot(x,n,offset)
 return z*((1<<(length//n*n+n))-1)//((1<<n)-1)&((1<<length)-1)
def flow(W,n,m,X,T,y,mask=0,tmax=1300,trace=False):
 a=spread(W,n,10,-10)|((X^mask)<<10)|(y<<(10+m));v=[];w=W;lo=-10
 for t in range(tmax+1):
  b=(a^spread(w,n,200,lo))&((1<<200)-1)
  if not b:return ('fix',t)
  j=(b&-b).bit_length()-1
  if trace and (t%T==0 or t<2*T):v.append((t,lo+j,hex((a>>j)&((1<<(m+1))-1))))
  if not trace and t>0:
   if t%T==0 and (lo+j-t//T)%n==0 and (a>>j)&((1<<m)-1)==X:return ('right',t,lo+j)
   if lo+j< -110:return ('left',t)
   if lo+j>200:return ('right?',t)
  h=(w>>((lo-1)%n)&1)
  a=(a<<1|h)^(a|(a>>1));w=rot(step(w,n),n,-1)
  if j>4:a>>=j-4;lo+=j-4
  if j<4:a=(a<<(4-j))|spread(w,n,4-j,lo+j-4);lo+=j-4
 if trace:return v
 return ('live',tmax,lo+j)
def stat(key,k):
 p=prep(key,k);w=p[2];rng=Random(22)
 for i in [None]+list(reversed(range(w))):
  S=Counter(flow(*p,rng.getrandbits(2400),mask=(1<<i if i is not None else 0),tmax=1200)for _ in range(16))
  print('flip',i,S.most_common(4),flush=True)
if __name__=='__main__':stat('21212121311022102210221023',5);stat('21212131002121212121212123',6)
