from collections import deque,Counter
Q="200212201220"
def line(q):
 return len(q),sum((b!='0')<<i for i,b in enumerate(q)),sum((b=='2')<<i for i,b in enumerate(q))
def bit(a,b):
 p,n,h=a
 if n.bit_count()%2:
  n|=n<<p;h|=h<<p;p*=2
 u=1
 while u<p:
  n^=n<<u;u*=2
 x=(n<<1)&((1<<p)-1)
 if b:x^=(1<<p)-1
 nz=x|h
 while not p%2:
  k=p//2
  if x>>k!=x&((1<<k)-1) or nz>>k!=nz&((1<<k)-1):break
  p=k;x>>=k;nz>>=k
 return p,nz,x
def transfer(a,w,c):
 for i in range(w):a=bit(a,(c>>i)&1)
 return a
def explore(start,pmax,limit=500000):
 l=[start];d={start:0};back=[[]];fwd=[];hist=[(0,0)]
 for j,x in enumerate(l):
  row=[]
  for b in (0,1):
   y=bit(x,b)
   if y[0]>pmax or (y not in d and len(d)>limit):row.append(-1);continue
   k=d.setdefault(y,len(l))
   if k==len(l):
    l.append(y);back.append([]);hist.append((j,b))
   back[k].append(j);row.append(k)
  fwd.append(row)
 ret={0};nxt=[0]
 for j in nxt:
  for k in back[j]:
   if k not in ret:ret.add(k);nxt.append(k)
 print('scope',pmax,'states',len(l),'return',len(ret),'periods',Counter(l[k][0] for k in ret))
 return l,d,fwd,back,ret,hist
if __name__=='__main__':
 for q in (Q,Q[::-1]):print(q,transfer(line(q),14,0x3e28)==line(q))
 for p in (12,24,48,96,192,384):explore(line(Q),p)
