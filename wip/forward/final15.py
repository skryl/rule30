from kit15 import *
from collections import deque
def extend(t,g):
 start=(t,)+tuple(tuple(map(int,C[i]))for i in g)
 d={start:('', '')};q=deque(d);z=[]
 while q:
  s=q.popleft();w,y=d[s]
  if ''.join(map(str,s[0]))==D and all(''.join(map(str,a))in C for a in s[1:]):
   z.append((w,y,[C.index(''.join(map(str,a)))for a in s[1:]]))
  for x in range(2):
   a=tick(s[0],x);b=int(a[2]==2)
   h=(a,)+tuple(tick(z,b)for z in s[1:])
   if h in d or len(set(h[1:]))<4:continue
   d[h]=w+str(x),y+str(b);q.append(h)
 return z,len(d)
def getinfo():
 for line in open('handoff15b.log'):
  if not line.startswith('score 4'):continue
  p=line.split();w=p[2];skip=int(p[4]);t=int(p[6]);pos=list(map(int,p[8:10]))
  g=[int(z.split(',')[0])for z in p[10:]]
  y=[z.split(',')[1]for z in p[10:]]
  ports=[''.join(r[i]for i in pos)for r in y]
  h=tuple(t//(3**i)%3for i in range(3))
  print(w,len(w),skip,h,g,ports,pos)
  print('extra',extend(h,g))
if __name__=='__main__':getinfo()
