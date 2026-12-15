from functools import lru_cache
from random import Random
from collections import Counter

def cycle(x,n):return (x>>1)|((x&1)<<(n-1))
def backward(T,C,D=0):
 a=C;b=D;A=[];S={};q=0
 while (a,b)not in S:
  S[a,b]=len(A);A.append(a);a,b=cycle(a,T)^(a|b),a
 return A,S[a,b]

def gate(T,phase=1,show=False):
 C=((1<<T)-1)^(1<<phase);A,i=backward(T,C);n=len(A)-i
 P=sum((A[j if j<i else i+(j-i)%n]&1)<<(T-j-1)for j in range(T))
 if show:print('T',T,'n',n,'pre',i,'P',hex(P),'U',list(map(hex,A[:8])),flush=True)
 return P

def G(w):return w^((w>>1)|(w>>2))
def advance(w,T,P):
 w=(w<<T)|P
 for _ in range(T):w=G(w)
 return w

def path(w,T,P,cap=90):
 for t in range(cap):
  if w&3==0:return t
  w=advance(w,T,P)
 return cap

def check(T):
 P=gate(T,show=True);r=Random(0);D=Counter(path(r.getrandbits(160),T,P)for _ in range(2048));print('D',D.most_common(6),'tail',sorted(D.items())[-10:])
if __name__=='__main__':
 for T in [5,6,7,8,9,10,11,12,13]:check(T)
