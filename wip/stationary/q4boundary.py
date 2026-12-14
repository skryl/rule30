import random,collections
from qcycles import find
k,p,V,D=find(4,1,8)
BB=[[V[7-i][0]>>t&1 for i in range(7)]for t in range(4)]
def fill(a,n,t=0):return sum(BB[t%4][(a+i)%7]<<i for i in range(n))
def drift(x,N=100):
 a=-(N//7+5)*7;d=fill(a,-a)
 y=d|(x<<-a);j=-a
 P=[]
 for t in range(N):
  z=y;w=fill(a+t,7,t)*((1<<(7*((j*2+6)//7)))//127)
  m=((z^w)&-(z^w)).bit_length()-1
  if m<0 or m>=j*2-20:return P
  P.append((m-j,(z>>m)&65535))
  y=y^((y>>1)|(y>>2));j-=1
 return P
if __name__=='__main__':
 for x in[fill(0,1024)^(1<<k)for k in range(7)]+[random.getrandbits(512)for _ in range(12)]:
  S=drift(x,160);A=[w[0]for w in S];print(A[:16],A[-8:])
