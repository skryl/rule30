from lift import *
def run(c,n):
 A,Y=c
 if Y.bit_count()%2:return
 x=Y
 k=1
 while k<n:
  x^=x<<k;k*=2
 M=(1<<n)-1
 x=(x<<1)&M
 yield x,x|A
 yield x^M,(x^M)|A

def explore(c,n):
 seen={c:None};Q=[c]
 for z in Q:
  for v in run(z,n):
   if v in seen:continue
   seen[v]=z
   Q.append(v)
 return seen
def test(P,U,n,a,b):
 x,y=a,b
 for j,u in enumerate(P):
  if O(x)!=int(U[j]):return 'unsafe'
  x=T(x,int(u),n);y=T(y,int(u),n)
 if x not in (a,b):return 'drift'
 c='hold' if x==a else 'flip'
 out,z=read(b,P)
 if y!=(a if c=='flip' else b) or out!=U:c+='*'
 return c
if __name__=='__main__':
 import collections as co
 n=26
 for k in (1,2):
  seen=explore(bits(U*k),17*k)
  print('w',k,len(seen))
  hits={}
  for c in seen:
   P=trits(c,17*k)
   for a,b in [(q0,q1),(q1,q0)]:
    act=test(P,U*k,n,a,b)
    if act=='unsafe':continue
    key=(a,act)
    if key not in hits:hits[key]=[]
    hits[key].append(P)
  for key,v in sorted(hits.items()):
   print(key,len(v),v[:2])
