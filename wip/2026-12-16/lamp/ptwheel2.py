from ptrotate import *
K=json.load(open('pttree3.json'))
C=[350608,425390,194959,121204,267552,55084]
N=225
U=K+C+[W]*N
def inspect2(do=False):
 for i,x in enumerate(X):
  h,y,_=adv(x,640,R)
  print('first',i,h,y%2**20)
  for f in range(2):
   e,z,p=adv(y^(f<<11),640,U)
   key=max((first(z^x),k)for k,x in enumerate(X))
   print('phase',i,f,e,key)
   if do:
    for q in R:z=ev(z<<19|q,13)
    print('next',z%2**20)
if __name__=='__main__':inspect2(True)
