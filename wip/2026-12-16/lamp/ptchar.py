def nxt(u,v,p):
 for b in [0,1]:
  z=b;c=0
  for t in range(p):
   c|=z<<t
   z=(u>>t&1)^((v>>t&1)|z)
  if z==b:yield c

def walk(u,v,p,n=999):
 seen={}
 for k in range(n):
  if (u,v)in seen:
   return ('cycle',k,k-seen[(u,v)])
  seen[u,v]=k
  a=list(nxt(u,v,p))
  if len(a)!=1:return('fork' if a else 'stop',k,u,v)
  u,v=v,a[0]
 return('long',n)
def nexts(u,p,n=999):
 return [walk(0,w,p,n)for w in nxt(u,0,p)]
if __name__=='__main__':
 for p in [2,4,8,16,32,64]:
  v=(1<<p)-1
  print(p,nexts(v,p,10000))
 for p in range(2,13):
  q=[u for u in range(1,1<<p)if any(v[0]=='fork'for v in nexts(u,p))]
  print(p,len(q),[(u,nexts(u,p))for u in q[:6]])
