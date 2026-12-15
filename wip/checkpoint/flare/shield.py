from subprocess import check_output
from frontgraph import *
def ready(L,p,m):
 y,v=get(L)
 n=L//__import__('math').gcd(L,v)
 s=','.join(str(y>>j&1) for j in range(L)).replace(',','')
 out=check_output(['./shield',*map(str,[n,L,v,p,m]),s],text=True)
 return list(map(int,out.split()))
def find(L,p):
 for i in range(3,20):
  r=ready(L,p,i)
  if r[2]:
   print(*r)
   return r
 print(L,p,'empty')
if __name__=='__main__':
 import sys
 L,*ps=map(int,sys.argv[1:])
 for p in ps:find(L,p)
