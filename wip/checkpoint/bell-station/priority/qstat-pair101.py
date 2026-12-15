exec(open('qstat-local101.py').read().split("if __name__")[0].replace("N=1800","N=660"))
def run(y,n):
 s=[y]
 for i in range(n):
  s.append(G(s[-1]))
 return s
rows=[run(BG[0]^(a<<(off+10))^(b<<(off+32)),N) for a in range(2) for b in range(2)]
def classified(x,t):
 d=x^BG[t]
 if not d:return 'S'
 k=(d&-d).bit_length()-1;p=k-off;u=(95+p+11*t)%101
 if u==93 and (x>>(k-3))&31==17:return 'R'
 if u==98 and x>>(k-3)&((1<<25)-1)==20123965 and x>>(k+22)&63 in FA:return 'L'
 return '?'
def fate(x,t):
 for u in range(t,N+1):
  z=classified(x,u)
  if z!='?':return z,u
  x=G(x)
 return '?',u
def endpoints():
 for row in rows:
  z,u=fate(row[0],0)
  d=row[u]^BG[u];p=(d&-d).bit_length()-1-off-3
  print(z,u,p,p+u, (row[u]>>(p+off))&((1<<31)-1) if p+off>=0 else None)
def possible(start=0,stop=150):
 for t in range(start,stop):
  a,b,c,d=[r[t] for r in rows]
  w=(~a)&b&c
  while w:
   m=w&-w; w^=m
   p=m.bit_length()-1-off
   yield t,p, ('OR' if m&d else 'XOR')
def tests():
 pts=[]
 for t,p,k in possible(stop=150):
  r=''.join(fate(row[t]^(1<<(p+off)),t)[0] for row in rows)
  pts.append((t,p+t,k,r))
 return pts
if __name__=='__main__':
 import collections
 endpoints()
 pts=tests();print(collections.Counter((k,r)for t,p,k,r in pts))
 for p in pts[:35]:print(p)
 for p in pts:
  if p[-1]=='LRRL':print('All',p)
