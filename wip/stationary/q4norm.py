from q4partner import *
def flip(g):return ((g&5)<<1)|((g&10)>>1)
def norm(files):
 out={}
 for f in files:
  for j,t,a,n,c,q,m in groups(f):
   if j!=-4 or t:continue
   P=run(a,n,c,q)
   if not P:continue
   g,i,u,v,T=P
   score=sum(len(S)for L in T for S in L)
   for e in range(12):
    for w in range(34):
     b=g^(15 if (e%6)%2 else 0)
     if w%2:b=flip(b)
     d=i+(e%6)*15+45*(e//6)+4*w
     key=(d,b)
     opt=(score,a,n,c,q,w,e,i,g)
     if key not in out or out[key]>opt:out[key]=opt
 for d in range(35,180):
  if all((d,b)in out for b in range(16)):
   print('cost',d)
   for b in range(16):print(b,*out[d,b])
   return
 print('none')
if __name__=='__main__':norm(['mdeep32.log','mdeep36.log'])
