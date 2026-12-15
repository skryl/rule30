from relay import *
import re

def G(x,n):return T(x,O(x),n)
def period(x,n):
 y=G(x,n);t=1
 while y!=x:
  t+=1;y=G(y,n)
 return t
def allpairs():
 for line in open("relo"):
  if line.startswith("pair"):
   n,x,y=re.findall('=([0-9a-f]+)',line)
   yield int(n),int(x,16),int(y,16)
if __name__=='__main__':
 from collections import Counter
 print(Counter((n,period(x,n),period(y,n)) for n,x,y in allpairs()))
 for i,(n,x,y) in enumerate(allpairs()):
  if i>10:break
  arr=[]
  for _ in range(period(x,n)):
   arr.append((O(x),x^y));x=G(x,n);y=G(y,n)
  print(n,'trit',''.join(str(a) for a,_ in arr),'diff',','.join(hex(d) for _,d in arr))
