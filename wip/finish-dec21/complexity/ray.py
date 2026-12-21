from phase import *
def fmt(x):return ''.join('2' if x[2]>>i&1 else '1' if x[1]>>i&1 else '0' for i in range(x[0]))
def valid(size):
 ss={0}
 for k in range(size):
  s2=set()
  for x in ss:
   for y in (0,1,2,3):
    p=y
    t=min(y,2)
    for i in range(k):
     a=(x>>(2*i))&3
     p^=(p<<1&2)|(1<<a)-1
     t|=min(p,2)<<(2*i+2)
    s2.add(t)
  ss=s2
 return ss
def legal(t,vs,m):
 return all(sum(int(c)<<(2*j) for j,c in enumerate(t[i:i+m])) in vs for i in range(len(t)-m+1))
def pre(a):
 ss=['']
 for x,y in zip(a,a[1:]+a[:1]):
  if x=='2':pp='0' if y=='2' else '12'
  else:pp=('2' if x=='1' else '1') if y=='2' else '0'
  ss=[s+c for s in ss for c in pp]
 return ss
def test(a,vs,m):
 ss=[u for u in pre(a) if legal(u,vs,m)]
 ok={(x,y) for x in ss for y in ss if legal(x+y,vs,m)}
 while True:
  aa={x for x,y in ok};bb={y for x,y in ok}
  nn={(x,y) for x,y in ok if x in bb and y in aa}
  if nn==ok:return ok
  ok=nn
if __name__=='__main__':
 l,d,fwd,back,ret,hist=explore(line(Q),12)
 for m in (5,8,10,12):
  vs=valid(m);print(m,len(vs))
  for i in sorted(ret):
   a=fmt(l[i]);edges=test(a,vs,m)
   if len(edges)>len(back[i]):print(i,len(edges),'preds',len({x for x,y in edges}),len(back[i]))
