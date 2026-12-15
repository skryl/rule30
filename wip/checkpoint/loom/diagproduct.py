from diagentropy import read,components
def code(p,x):
 a,b=0,x
 for j in range(2,2*p+2):
  a,b=b,(a>>1)^(a|b)
 return b&1
def product(p,C,q,D):
 out={}
 for x in C:
  f=code(p,x)
  for y in D:
   z=((f^(y&1))<<(p-1))|(x>>1)
   if z in C[x]:
    out[(x,y)]={(z,w) for w in D[y]}
 return out
def prune(G):
 while True:
  S=set(G)
  A=set.union(set(),*G.values())
  G={v:G[v]&S for v in S&A if G[v]&S}
  if set(G)==S:return G

if __name__=='__main__':
 L=[(p,C) for p,V in read() for _,C in components(p,V)]
 for p,C in L:
  for q,D in L:
   G=prune(product(p,C,q,D))
   if G:print(p,q,len(G),sum(len(v)>1 for v in G.values()))
