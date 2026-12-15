from glide import *
def run(h,m,t,a,Q,w,rel):
 B=(1<<(w-1));mask=B*2-1
 q=(m+39*t+a)%143
 c=h.bit(q-1);b=h.bit(q-2);z=h.bit(q)
 nx=set()
 for x in Q:
  if rel:
   e=((x<<2|c<<1|b)^(x|x<<1|c))&mask
   nx.add(e)
  else:
   if c==0 and x&1!=z:return
   e=((x<<1|c)^(x|x>>1))&mask
   nx.update((e,e^(~x&B)))
 return frozenset(nx)
def route(w=5):
 c=hot(5);T=26
 q=frozenset(range(1,1<<w,8))
 Q={(5,q):[(5,q)]};M=dict(c.branches())[19]
 for t in range(T):
  Z={}
  for (a,x),r in Q.items():
   for rel in [0,1]:
    if a-rel< -6 or a-rel-(25-t)> -6:continue
    y=run(c,18,t,a,x,w,rel)
    if y:
     k=a-rel,y
     if k not in Z:Z[k]=r+[k]
  Q=Z
 for (a,y),r in Q.items():
  if all((x&31) in M for x in y):
   return r
if __name__=='__main__':
 for w in range(5,9):
  r=route(w)
  if r:print('w',w);break
 print([(a,hex(sum(1<<x for x in q))) for a,q in r])
