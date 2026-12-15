from glide import *
def prefix(x,p):
 y=x<<1;d=1
 while d<p:y^=y<<d;d*=2
 return y&((1<<p)-1)
def search(L=143,m=1,limit=20000,depth=500):
 y,v=get(L);p=m*L
 F=[sum((y>>((j+(v+1)*t)%L)&1)<<t for t in range(p))for j in range(L)]
 a,b=F[0],F[1];mask=(1<<p)-1
 Q={(a^mask,b):1};seen=set(Q)
 sizes=[]
 for k in range(1,depth+1):
  A,B=F[-k%L],F[(1-k)%L]
  Z={}
  for (a,b),d in Q.items():
   x=a|b
   if x.bit_count()%2:continue
   z=prefix(x,p)
   for t in [z,z^mask]:
    r=d|(int(t!=A)<<k)
    if (t,a)==(A,B):print('hit',L,m,k,hex(d));return
    if (t,a) in seen:continue
    seen.add((t,a));Z[t,a]=r
  sizes.append(len(Z))
  Q=Z
  if not Q or len(seen)>limit:break
 print(L,m,k,'total',len(seen),'live',len(Q),'peak',max(sizes),'widths',sizes[:14],flush=True)
if __name__=='__main__':
 import sys
 for m in map(int,sys.argv[1:]):search(143,m,100000,500)
