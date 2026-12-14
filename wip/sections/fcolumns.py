from fguard import *

def f(u,c):
 return run(u|(c<<14),8)&1

def truth(u):return sum(f(u,c)<<c for c in range(8))
def key(y,k):return (y>>(126+k-14))&16383

def walls(seed=2,P=8,D=14,n=2400):
 v=template(n=n,flip=seed)
 for i,j in zip(v[-2:],v[-1:]):
  print('agree',low(i[2]^j[2])-126)
 held=low(v[-2][2]^v[-1][2])-126
 score=Counter()
 for k in range(held,held+256):
  funs=Counter(truth(key(x[2],k))for x in v[-100:])
  score.update(funs.keys())
  if k<held+32 or not all(v in (0,85,170,255)for v in funs):print(k,{format(a,'08b')[::-1]:b for a,b in funs.items()})
 print(score)
def graph():
 H={};ok=[]
 for p in range(1<<14):
  k=truth(p);H[p]=k
  if k in [0,85,170,255]:ok.append(p)
 print(len(ok),Counter(H.values()).most_common(32))
if __name__=='__main__':
 walls()
 graph()
