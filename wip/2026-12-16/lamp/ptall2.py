from ptall import *
other=[e for e in need if e not in pairs]
edges=pairs+other
def begin(z,w,f):
 u,y,_=adv(z,w,R)
 u,y,_=force(y,u,6)
 y=(y<<19)|W
 t,c=best(y,u+19,8);y=ev(y,8)^(f<<22)
 t,c=best(y,t,5);y=ev(y,5)%2**t
 w,y,p=force(y,t,8)
 return w,y
def init8(w=850):
 return [begin(x,w,f)for f in range(2)for x in X]

def chooses(xs,n,cost,floor,rng,limit=12):
 cs=[streams(x,n)for x in xs];mask=(1<<n)-1
 D=deltas(cs,edges)
 if max(D)>=2*n-22:return
 cap=[max(floor,x)for x in D]
 def gen(c,j,q):
  d=0;mx=0
  for k in range(4):
   u,v=pairs[k]
   d+=max(0,edge2(c[u],c[v])-cap[k]+j-18)
   if d>cost:return
  for k in range(4,len(edges)):
   u,v=edges[k]
   mx=max(mx,edge2(c[u],c[v])-cap[k]+j-18)
   if d+mx>cost:return
  if j<0:
   if q in safe:yield q,[edge2(c[u],c[v])-26 for u,v in edges]
   return
  states=[(low(((u|v)<<1)&mask,n),u) for u,v in c]
  for b in ([0,1]if not rng or rng.getrandbits(1)else [1,0]):
   s=states if not b else [(u^mask,v)for u,v in states]
   yield from gen(s,j-1,q|b<<j)
 yield from itertools.islice(gen(cs,18,0),limit)

def trial(seed=0,iw=850,N=380,floor=56):
 rng=random.Random(seed);ys=init8(iw);xs=[y for h,y in ys]
 D=countd(xs,edges);qs=[]
 for j in range(N):
  got=None
  for l in [8,12,16,20,25,32]:
   opts=list(chooses(xs,max(D)//2+32,l,floor,rng,10))
   if opts:
    got=min(opts,key=lambda o:(sum(max(floor-20,v)for v in o[1][:4])+max(o[1][4:])*1.5,max(o[1]),rng.random()));break
  if not got: print('fail',j,D);break
  q,D=got;qs.append(q);xs=move(xs,q)
  if min(D)<12 or j%8==0:D=countd(xs,edges,max(D)//2+52)
  if (j+1)%15==0:
   print(seed,j+1,l,D[:4],'extra',max(D[4:]),flush=True)
  if (max(D)<floor+12 and (j+1)%3==0)or max(D)>1350:break
 print('final',seed,len(qs),max(D),D[:4],max(D[4:]),flush=True)
 print('widths',[[adv(y,h,qs)[0]for h,y in init8(i)]for i in [640,680,720,780,850]],flush=True)
 json.dump(qs,open('ptall2_%d.json'%seed,'w'))
 return qs,xs
if __name__=='__main__':trial(4)
