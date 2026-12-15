exec(open('qstat-shore-nor.py').read().rsplit('if __name__',1)[0]);
def eq(T,L):
 C=((1<<T)-1)^2;A,i=backward(T,C);n=len(A)-i
 assert i<=1
 # bit zero at station, data x0 at bit one
 return sum((A[-j%n]&1)<<j for j in range(L))

def measure(T,L):
 P=gate(T);Y=eq(T,4*L+1000)>>1
 for j in [30,60,120,240,480,960,1950]:
  if j>L:break
  V=[]
  for mask in [0,1,3,5,11,15]:
   y=(Y^(mask<<j)) if mask else (Y&((1<<j)-1));u=path(y,T,P,4*j//T+80)
   V.append(u)
  print(T,j,V,flush=True)
if __name__=='__main__':
 for t in [3,4,5,6,7]:measure(t,2000)
