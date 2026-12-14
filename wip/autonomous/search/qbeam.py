from qgraph import *
from watched import tick
from p9hiddencheck import vf
def dif(a,b):
 return ((a^b)&(b-a)).bit_length()-1 if a!=b else 100
def df(a,b):
 z=a^b
 return (z&-z).bit_length()-1 if z else 100
def score(A):
 return tuple(sorted((df(A[0],A[2]),df(A[1],A[3])),reverse=True))
def hot(A,k):
 return [tuple(int(bool(x&(3<<(6-k))))for x in A)for k in range(1,7)]
def run(X=WORDS,t=50,beam=100000):
 S={tuple(X):0}
 for n in range(t):
  D={}
  for A,P in S.items():
   V=tuple(tick(1,x)for x in A)
   D[V]=P|(1<<n)
   if not any(x&1 for x in A):
    D[tuple(x^1 for x in V)]=P
  keys=sorted(D,key=score)
  cnt=Counter(tuple(hot(A,1))for A in keys[:min(len(keys),100)])
  print(n+1,len(D),score(keys[0]),len(cnt),hex(D[keys[0]]),flush=True)
  S={k:D[k]for k in keys[:beam]}
if __name__=='__main__':run()
