def shift(x,p,t=1):
 t%=p
 return ((x>>t)|(x<<(p-t)))&((1<<p)-1)
def clock(seq):
 p=sum(seq);c=(1<<p)-1;t=0
 for d in seq:
  t+=d;c^=1<<(t-1)
 return p,c
def lis(seq,n=10000):
 p,c=clock(seq);d=0
 for t in range(n):
  yield c,d
  c,d=shift(c,p)^(c|d),c
def analyze(seq=(8,10),bound=2100):
 p,c=clock(seq);v=list(lis(seq,bound))
 D={}
 for j,x in enumerate(v):
  if x in D:break
  D[x]=j
 else: print('no return');return
 a=D[x];w=j-a
 print(seq,p,c,a,w,hex(x[0]),hex(x[1]))
 for r in range(p):
  y=tuple(shift(z,p,r) for z in x)
  if y in D: print(r,D[y]-a,end=' / ')
 print()
if __name__=="__main__":
 for s in [(8,10),(10,8),(8,8,16),(8,12),(8,11),(8,18),(10,),(11,),(13,),(12,)]:analyze(s,12000)
