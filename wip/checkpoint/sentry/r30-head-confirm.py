from watch_head_sentry import *
from collections import Counter
L = 36
mask = (1 << L)-1
def succ(x,t):
 b=958>>(t%10)&1
 y=tick(x,b)&mask
 yield y
 if not (x>>(L-1)):yield y^(1<<(L-1))
def valid(x):
 return x% (1<<28)==CORE and x>>28&15 in VALID
bad=list(frontier(True))
safe=list(frontier(False))
def pack(x,i,w):return (x>>(i-1))% (1<<w)
def seen(start, i,w):
 return {pack(x,i,w) for S in start for x in S}
def match(x,W):return pack(x,*W[:2])==W[2]
def check(W,T=40):
 reach=bad[20]
 safe_returns=[]
 counts=[]
 for t in range(20,T+1):
  p={x for x in reach if not match(x,W)}
  counts.append(len(reach)-len(p))
  if not p:return safe_returns,counts
  if t%10==0:
   safe_returns+=[(t,x) for x in p if valid(x)]
   p={x for x in p if not valid(x)}
  if not p:return safe_returns,counts
  if len(p)>5000:return None
  if t<T:reach={y for x in p for y in succ(x,t)}
def search(wmax=8,T=40,includeBad=True):
 variants=[safe[:20],bad[:20]] if includeBad else [safe[:20]]
 histories=[s for p in variants for s in p]
 ext=[bad[20]]
 for t in range(20,T):
  ext.append({y for x in ext[-1] for y in succ(x,t)})
  if len(ext[-1])>5000:break
 for w in range(1,wmax+1):
  count=0
  for i in range(1,L-w+2):
   for z in seen(ext,i,w)-seen(histories,i,w):
    W=(i,w,z)
    g=check(W,T)
    if not g:continue
    s,c=g
    if not s:continue
    count+=1
    if count<10:print(W,bin(z),len(s),Counter(t for t,x in s), 'rejects',[(i+20,a) for i,a in enumerate(c) if a])
  print('size',w,count)
if __name__=='__main__':search(8,40)
