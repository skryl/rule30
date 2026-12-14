from q18 import shift
def trans(p,x):return shift(x[0],p)^(x[0]|x[1]),x[0]
def find(p,c,q,L=300000):
 x=(c,q);D={};X=[]
 while x not in D:
  if len(X)>=L:return None
  D[x]=len(X);X.append(x);x=trans(p,x)
 return D[x],len(X)-D[x],X,D
def sync(Y):
 P={(a,b)for a in (0,1)for b in (0,1)}
 for j,v in enumerate(Y):
  P={(v^(a|b),a)for a,b in P}
  if len(P)==1:return j+1
 return None
def stats(p,c,q,show=True):
 h=find(p,c,q)
 if not h:return
 d,w,X,D=h;x=X[d]
 r=[(j,D[v]-d)for j in range(p)if(v:=tuple(shift(b,p,j) for b in x))in D]
 B=[sync([y>>t&1 for y,_ in (X[d:]*3)])for t in range(p)]
 if show:print(p,hex(c),hex(q),'lows',[i for i in range(p)if not(c>>i&1)],d,w,r[:6],'sync',B)
 return d,w,B
if __name__=='__main__':
 for row in open('e16.log'):
  if row.startswith('seconds'):continue
  w,p,c,n,r,*seq=row.split()
  for s in seq:
   if s.startswith('q'): stats(int(p[1:]),int(c[1:]),int(s[1:]))
