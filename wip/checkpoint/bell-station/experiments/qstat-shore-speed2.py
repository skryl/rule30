exec(open('qstat-shore-speed.py').read().rsplit('if __name__',1)[0])
from heapq import nlargest
def speed(self,T,K):
 V={(frozenset(range(self.S)),i,j):(0,()) for i in range(2) for j in range(2)}
 ranks=[]
 for t in range(T):
  P={}
  for (a,l,r),(n,p) in V.items():
   C,b=self.next(a,l,r)
   for y in C:
    z=(n+b,p+((l+2*r,b),))
    if y not in P or z>P[y]:P[y]=z
  if len(P)>K:P=dict(nlargest(K,P.items(),key=lambda x:x[1]))
  V=P
  ranks.append(max(V.values())[0])
 p,q=max(V.values())
 print('best',p,'ranks',ranks[-20:]);print(q[-60:])
if __name__=='__main__':speed(Model(int(sys.argv[1])),int(sys.argv[2]),int(sys.argv[3]))
