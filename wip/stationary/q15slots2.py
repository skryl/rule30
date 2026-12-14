from q15slots import *
def find(x,n):
 H=[None]*n;miss=[]
 for k in range(n):
  J=range(max(16,25*k-150),max(26,28*k+130));L=list(J)
  for j in sorted(L,key=lambda z:abs(z-(26*k+17))):
   if x>>j&1 or sim(x|(1<<j),k+1)!=k:continue
   H[k]=j;break
  if H[k] is None:miss.append(k)
 return H,miss
if __name__=='__main__':
 for f in ('beam3.log','beam2.log'):
  for p in reversed(list(map(str.split,open(f)))):
   if int(p[1])<22:break
   x=int(p[-1],0);n=sim(x,60)
   if n<25:continue
   H,M=find(x,n)
   print(*p[:2],n,M,H,flush=True)
   if not M:break
