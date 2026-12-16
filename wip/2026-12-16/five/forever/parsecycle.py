from wm import *
import glob
from math import gcd

def neutral(p):
 a=set('0124')
 for _ in range(6):a={d for d in a if act(p,d)[0]==p and set(act(p,d)[1])<=a}
 return ''.join(sorted(a))
def states(r):
 for x in open(r):
  a=x.strip().split()
  if not a or a[0]!='cycle':continue
  _,j,rev,k,d,h,n,p,w=a
  if int(rev):w=w[::-1];j=-int(j)
  yield int(j),int(k),int(d),p,w

def block(j,p,w):
 k=len(p);d=gcd(k,j);u=p[abs(j):]+p[:abs(j)];r=u if j<0 else p
 a,b=act(r,w);assert a==(p if j<0 else u)and b==w,(a,b,p,u,w)
 if j<0:p=u
 t=[(p,w)]
 for i in range(1,k):
  r,y=t[-1];q,w=sweep(int(r[0]),y);t.append((r[1:]+r[0],w))
 if d==1:
  h=pow(j,-1,k);v=''.join(t[i*j%k][1]for i in range(h));assert act(p,v)==(p[1:]+p[0],v)
  return p,v
 return p,''
if __name__=='__main__':
 for name in sorted(glob.glob('del??.log')):
  for j,k,d,p,w in states(name):
   t=block(j,p,w);a=neutral(p)
   print(name,j,k,d,p[:28],w,a if a else '-',len(t[1]))
