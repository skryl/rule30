exec(open('qstat-bbell-gate260.py').read().rsplit('if __name__',1)[0])
from collections import Counter
from random import Random
W=x
def ext(j,d):return ((W|(W<<260))>>(j%260))&((1<<d)-1)
def fields(j,d):
 return tuple((ext(j-1+104*t,2),ext(j+1+104*t,d))for t in range(5))
def evolve(x,h):return ((x<<2)|h)^((x<<1)|(h>>1)|x)
def walk(x,f,d):
 t=0
 while t<d*5+10:
  h,b=f[t%5]
  a=(x^b)&((1<<d)-1)
  if a==0:return 0,t,x
  if a==1<<(d-1):return 1,t,x
  x=evolve(x,h)
  t+=1
 raise AssertionError((x,d,f))
def stats(j,d,N=5000):
 f=fields(j,d)
 r=Random(j)
 A=Counter(walk(r.getrandbits(d),f,d)[:2] for _ in range(N))
 R=[k for (a,k) in A if a==0]
 print(j,d,'prob',round(sum(A[0,k]for k in R)/N,3),'t',min(R),max(R), 'mode',A.most_common(2),flush=True)
if __name__=='__main__':
 for i in range(5):
  stats(52*i+1,19)
  stats(52*i+20,33)
