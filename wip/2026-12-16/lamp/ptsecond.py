from ptexit import *
xs=list(orbit(w=2100))
init=xs[1]
X=(xs[6],xs[16],xs[11],xs[1])
def guide(a,b,seed,width=1900,maxfirst=11):
 rng=random.Random(seed);qs=[]
 for t in range(220):
  d=first(a^b)
  if d<0:return
  if d<=maxfirst:return qs
  r=choose(a,b,width,rng,700)
  if not r:return
  q,a,b=r;qs.append(q)
def second(seed):
 a,b=[adv(x,1800,R)[1]for x in X[:2]]
 return guide(a,b,seed)
def longok(t=105,iw=524):
 vals=[force(init^(a<<221)^(b<<518),iw,t) for a in range(2)for b in range(2)]
 room=[min(w,first(z^x))for (w,z,_),x in zip(vals,[*X[:3],X[2]])]
 stable=[v for v in range(524,min(room)+1) if min(force(x,v,20)[0] for x in X[:3])>=v]
 return max(stable+[0]),room
if __name__=='__main__':
 for iw in [524,542,560,580,600,620]:
  print(iw,longok(105,iw))
 qs=second(33)
 print('seed 33',len(qs))
 for w in range(524,581,3):
  ys=[adv(x,w,R+qs)for x in X[:3]]
  print(w,[z[0]for z in ys],[z[1]%2**42 for z in ys])
