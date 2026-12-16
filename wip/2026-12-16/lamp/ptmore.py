from ptfifo import *
def measure(turns=5000,bound=24000,q=W,x=None):
 if x is None:x=init|random.Random(7604).getrandbits(bound)<<2100
 mask=(1<<bound)-1
 ring=[]
 for j in range(turns):
  if not j%500 and j:
   print(j,[first(x^ring[-p])for p in [5,10,20,40,80,160]],flush=True)
  ring.append(x)
  if len(ring)>160:ring.pop(0)
  x=ev(x<<19|q,13)&mask
 return ring
if __name__=='__main__':measure(12001,45000)
