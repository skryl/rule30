from ptsecond import *
from collections import Counter
def settle(z,k=165,width=950):
 mask=(1<<width)-1
 for _ in range(k):z=ev(z<<19|W,13)&mask
 return z
def signature(z):
 return (1-(z>>221&1))*2 + (1-(z>>518&1))
def tag(z,check=521):
 a=signature(z)
 return a if (z^X[a])%(1<<check)==0 else -1
def scores(z,k=165,ii=221,js=range(222,620)):
 current=[tag(settle(z^(a<<ii),k))for a in range(2)]
 print('base',current)
 bins=Counter()
 for j in js:
  s=[tag(settle(z^(a<<ii)^(1<<j),k))for a in range(2)]
  bins[tuple(s)]+=1
  if min(*s,*current)>=0 and len(set(s+current))==4:
   print('FOUND',ii,j,current,s,hex(z),flush=True)
   return j
 print('none',bins)
if __name__=='__main__':
 for i in [1,11,6,16]:
  z=xs[i]%(1<<660)
  print('phase',i,flush=True)
  if scores(z):break
