from kit15 import *
v={}
for w in W:
 g=act(w);print(w,g)
 for i in range(5):v[g[i]]=val(w,C[i])[2]
 S2=[]
 for i,y in sorted(v.items()):
  print('state',i,y,end=' ')
  l=[]
  for j in range(len(y)):
   h=y[:j]+str(1-int(y[j]))+y[j+1:]
   t={split(q,h)[0]for q in S}
   z=C.index(''.join(map(str,next(iter(t)))))if len(t)==1 and ''.join(map(str,next(iter(t))))in C else -1
   l.append(z)
  S2.append(l)
  print(''.join(str(x)if x>=0 else '_'for x in l))
 for j in range(len(A)):
  p=[row[j]for row in S2]
  if min(p)>=0 and p!=list(range(5)):print(j,p)
 for j,k in itertools.combinations(range(27),2):
  dd=defaultdict(list)
  for i,z in sorted(v.items()):dd[z[j]+z[k]].append(i)
  if len(dd)==4:
   ss=tuple(''.join(map(str,dd[z]))for z in ['00','01','10','11'])
   if j<3: print(j,k,ss)
