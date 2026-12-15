exec(open('r30-head-confirm.py').read().split("if __name__")[0])
profiles=[next(iter(s)) for s in safe[:20]]
def describe(m):
 c=''.join(str(x>>(m-1)&1) for x in profiles)
 line=int(c[::-1],2)
 d=''.join(str(x>>m&1) if not(x>>(m-1)&1) else '-' for x in profiles)
 return c,d,line
def band(m,k,full=False):
 c,d,L=describe(m)
 s={x>>m&((1<<k)-1) for x in safe[0]|bad[0]}
 inject=lambda x,neg:(x^ (neg<<(k-1)))
 for laps in range(50):
  h=s.copy()
  miss=[]
  for t in range(20):
   if d[t]!='-':
    misses={x for x in h if x&1!=int(d[t])}
    miss.append((t+1,len(misses)))
    h-=misses
   h={inject(tick(x,int(c[t]))%(1<<k),neg) for x in h for neg in range(2-(x>>(k-1)))}
  if h<=s:break
  s|=h
 return s,miss,laps
def low(z,k,t,m):
 c,d,L=describe(m);x=z
 for j in range(t+1):
  if d[j]!='-':
   if k<1:return
   if x&1!=int(d[j]):return j+1
  if k==0:return
  k-=1-x>>(k-1) if False else 1-(x>>(k-1))
  x=tick(x,int(c[j]))%(1<<k)
 return 0
def solve(m=26,r=12,t=15):
 print(m,describe(m))
 selected=None
 for k in range(4,r):
  s,g,laps=band(m,k);print(k,len(s),laps,g)
  if len({a for a,b in g if b})==1 and not selected:selected=(k,s)
  if k<=7:print(' ',sorted(s))
 if not selected:return
 k,s=selected;print('first',k)
 for n in range(k,20):
  states={x for x in range(1<<n) if x%(1<<k) in s}
  cls=Counter(low(x,n,t,m) for x in states)
  print(n,cls)
  if None not in cls:
   print('positive',len(states),[hex(x) for x in sorted(states) if low(x,n,t,m)][:12]);break
if __name__=='__main__':solve()
