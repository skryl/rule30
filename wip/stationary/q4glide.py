from q4counter import *
def bg(k,t0=0,p=28):return sum(BB[(t+t0)%4][(t-k)%7]<<t for t in range(p))
def left(a,b,p=28):
 q=a|b
 if q.bit_count()&1:return []
 w=0;m=(1<<p)-1
 for t in range(1,p):w|=(((w|0)>>(t-1)^q>>(t-1))&1)<<t
 return [w,w^m]
def glide(p=28,N=80):
 C=[bg(k,p=p)for k in range(7)]
 A={(C[6],C[0]^((1<<p)-1)):1}
 for j in range(1,N):
  D={}
  for (a,b),z in A.items():
   for y in left(a,b,p):
    if (b,y)==(C[(j-1)%7],C[j%7]):return j,z
    D[b,y]=z|((y^C[j%7])&1)<<j
  A=D
  if not A or len(A)>500000:return j,len(A),'failed'
 return len(A)
if __name__=='__main__':
 for p in[28,56,112,224,448]:print(p,glide(p))
