exec(open('r30-head-flush.py').read().split("if __name__")[0])
def cls(y,n,show=False):
 w=n+28
 x=((y%(1<<n))<<28)|CORE
 for t in range(181):
  c=(958>>(t%10))&1
  if w<1:return
  if t>=20 and t%10==0:
   if w>=32 and x%(1<<28)==CORE and (x>>28)&15 in VALID:return 'restored',t,x>>28&15
   if w>=13 and x%8192 in STABLE:return 'stable',t
  if not c and x&1:return 'alarm',t
  w-=1-(x>>(w-1))
  x=tick(x,c)% (1<<w)
def bsearch(y):
 a,b=8,150
 while b>a+1:
  c=(a+b)//2
  if cls(y,c):b=c
  else:a=c
 return b
def run(count):
 best=(999,)
 r.seed(1492)
 for i in range(count):
  a=r.choice((89,217,57))
  y=a+(r.getrandbits(92)<<8)
  if sample(y,171)!=('alarm',170):continue
  for j in range(7,22):
   z=y^(1<<j)
   if not active(z):continue
   p=sample(z,41)
   if p[:2] != ('restored',40):continue
   h=bsearch(y);k=bsearch(z);f=cls(z,k)
   if f is None:continue
   rank=(max(h,k),h+k,-j)
   if rank<best:print('best',i,rank,h,k,hex(y%(1<<max(h,k))),hex(z%(1<<max(h,k))),j,f,flush=True);best=rank
if __name__=='__main__':run(50000)
