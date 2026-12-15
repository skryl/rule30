exec(open('qstat-shore-nor.py').read().rsplit('if __name__',1)[0]);
from math import gcd

def eq(T):
 C=((1<<T)-1)^2;A,i=backward(T,C);n=len(A)-i;h=gcd(n,T);R=0
 for j,a in enumerate(A[i:]):
  for t in range(T):
   if (a>>t)&1:R|=1<<((t-j)%h)
 print('T',T,'n',n,'pre',i,'h',h,'protected',bin(((1<<h)-1)^R),flush=True)
if __name__=='__main__':
 for T in range(3,14):eq(T)
