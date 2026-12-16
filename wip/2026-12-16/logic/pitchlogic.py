from pitchrelay import *
MASK=1048575
@ft.lru_cache(None)
def opcase(g,s):
 u,w,h=go(norm(s),g[:1]);q=(u<<19)|g[1]
 n,a=paths(q,w+19,4);m,b=paths(q,w+19,12)
 y,z,r=go(norm(s),g)
 t=5 if z<20 else val(y&MASK)
 p=evo(q,4)>>27&1 if n>=28 else 2
 v=evo(q,12)>>19&1 if m>=20 else 2
 return t,p,v
@ft.lru_cache(None)
def mapping():
 ans=[]
 for g,t in operations().items():
  if len(g)!=3:continue
  o=[opcase(g,i)for i in range(5)]
  ans.append((g,tuple(row[0] for row in o),sum((row[1]==0)<<j for j,row in enumerate(o)),sum((row[2]==0)<<j for j,row in enumerate(o))))
 return ans
@ft.lru_cache(None)
def span(mask,dark):
 out={}
 for g,t,p,v in mapping():
   if mask&~p or (dark and mask&~v):continue
   if any(t[j]==5 for j in range(5)if mask>>j&1):continue
   y=tuple(c if mask>>i&1 else 5 for i,c in enumerate(t))
   out.setdefault(y,g)
 return out
def steps(initial,cut=5,quiet=(2,4)):
 tree=[{initial:()}]
 for i in range(cut):
   h={}
   for s,trail in tree[-1].items():
     mask=sum(1<<j for j in set(s))
     for m,g in span(mask,i%5 in quiet).items():
       y=tuple(m[j]for j in s)
       h.setdefault(y,trail+g)
   tree.append(h)
 return tree
def closed(stages):
 out={}
 for s,tr in stages.items():
  if all(j in G for j in s):out[tuple(G.index(j)for j in s)]=tr
 return out
ID=tuple(range(4))
MARGIN={name:tuple(f(k//2,k%2)for k in range(4)) for name,f in {
 'same':lambda a,b:2*a+b, 'swap':lambda a,b:a+2*b,
 'nand':lambda a,b:2*(not (a and b))+b,
 'and':lambda a,b:2*(a and b)+b,
 'toggle':lambda a,b:2*(a^b)+b,
 'sieve':lambda a,b:2*(a and b)+(a and not b),
 'a':lambda a,b:2*a, 'not':lambda a,b:2*(not a)+b,
 'nor':lambda a,b:2*(not (a or b))+b,
 'tag0':lambda a,b:2*(a and b)+a,
 'tag1':lambda a,b:2*(a and not b)+a,
 'write0':lambda a,b:2*(0)+(a^b),
 'write1':lambda a,b:2*(1)+(a^b)
}.items()}
if __name__=='__main__':
 print(len(mapping()))
 for init in (I,G):
  q=steps(init,10)
  for i in (5,10):
   m=closed(q[i]);print(init,i,len(q[i]),len(m),Counter(len(set(j))for j in m))
   print([(k,t)for k,t in MARGIN.items()if t in m])
   for k in ('nand','sieve','toggle'):
    print(k,m.get(MARGIN[k]))

def maps0(src,tgt,dark):
 return [(tuple(tgt.index(m[i])for i in src),g)for m,g in span(sum(1<<i for i in src),dark).items()
          if all(m[i]in tgt for i in src)]
def coverage():
 for s in (I,G):
  for t in (I,G):
   for b in (False,True):
    ops=maps0(s,t,b)
    print(s,t,b,len(ops),Counter(len(set(j))for j,g in ops))
    print('permutations',[(j,g[:2])for j,g in ops if len(set(j))==4])
def force(states,inits=(I,G),dark=(2,4)):
 out={}
 for ini in inits:
  tree=[{ID:()}]
  s=ini
  for i,t in enumerate(states):
    edges=maps0(s,t,i%5 in dark)
    layer={}
    for a,w in tree[-1].items():
      for b,g in edges:
        v=tuple(b[j] for j in a)
        layer.setdefault(v,w+(g,))
    tree.append(layer)
    s=t
  out[ini]=tree
 return out
SETS=[tuple(i for i in range(5)if i!=j)for j in range(5)]
def best():
 options=sorted(itertools.product(SETS,repeat=4))
 best=(0,)
 for p in options:
   trees=force(p+(G,))
   score=sum(len(tree[-1])for tree in trees.values())
   if score>best[0]:
     best=(score,p)
     print(best,[list(map(len,t))for t in trees.values()])
   if score==512:break
 return best


ORIGINAL=[[[152106, 473004], 320585], [[153035, 421434], 730185], [[152899, 494063], 730185], [[154672, 126345], 975945], [[154431, 219270], 205897], [[152106, 473004], 730185], [[153035, 421434], 320585], [[152899, 494063], 205897], [[154672, 126345], 205897], [[154431, 219270], 975945], [[152106, 473004], 107593], [[153035, 421434], 107593], [[152899, 494063], 975945], [[154672, 126345], 107593], [[154431, 219270], 730185], [[152106, 473004], 205897], [[153035, 421434], 205897], [[152899, 494063], 107593], [[154672, 126345], 730185], [[154431, 219270], 320585], [[152939, 448445], 730185], [[152943, 27464], 320585], [[152899, 358672], 107593], [[154628, 168368], 107593], [[152939, 448445], 107593], [[152943, 27464], 107593], [[152899, 358672], 320585], [[154628, 168368], 205897], [[152939, 448445], 320585], [[152943, 27464], 730185], [[152899, 358672], 975945], [[154628, 168368], 730185], [[152939, 448445], 975945], [[152943, 27464], 205897], [[152899, 358672], 730185], [[154628, 168368], 320585], [[152950, 382448], 107593], [[152896, 425083], 107593], [[152950, 382448], 975945], [[152896, 425083], 320585], [[152950, 382448], 320585], [[152896, 425083], 975945], [[152950, 382448], 730185], [[152896, 425083], 205897], [[152920, 139966], 107593], [[152899, 219270], 975945], [[152920, 139966], 975945], [[152899, 219270], 205897], [[152920, 139966], 320585], [[152899, 219270], 730185], [[152920, 139966], 730185], [[152899, 219270], 320585], [[154683, 41298], 205897], [[154683, 41298], 107593], [[154683, 41298], 975945], [[154683, 41298], 730185], [[152898, 179793], 205897], [[152898, 179793], 107593], [[152898, 179793], 975945], [[152898, 179793], 320585]]
BASE={tuple(g)+(W,):set()for g,s in ORIGINAL}
for g,s in ORIGINAL:BASE[tuple(g)+(W,)].add(val(s))
masks={g:sum(1<<j for j in s)for g,s in BASE.items()}
@ft.lru_cache(None)
def tab():
 return {g:(t,p,v)for g,t,p,v in mapping()}
def route(s,alpha,n=5):
 maps=tab()
 tree=[{s:()}]
 for i in range(n):
   r={}
   dark=i%5 in (2,4)
   for g,m in alpha.items():
    t,p,v=maps[g];bits=m&p&(v if dark else 31)
    for u,tr in tree[-1].items():
     if any((bits>>j&1)==0 for j in u):continue
     w=tuple(t[j]for j in u)
     if 5 not in w:r.setdefault(w,tr+(g,))
   tree.append(r)
 return tree


@ft.lru_cache(None)
def perm_steps(src):
 ans={}
 for g,t,p,v in mapping():
   if any((p>>j&1)==0 or t[j]==5 for j in src):continue
   out=tuple(t[j]for j in src)
   if len(set(out))<4:continue
   lit=sum(((v>>j&1)==0)<<i for i,j in enumerate(src))
   ans.setdefault((out,lit),g)
 return ans
def walk(src,pins,n=5,start=0):
 layer=[{src:()}]
 for i in range(start,n):
   m={}
   for s,path in layer[-1].items():
     for (out,lit),g in perm_steps(s).items():
       if i in pins and pins[i]!=lit:continue
       m.setdefault(out,path+(g,))
   layer.append(m)
 return layer
def sep():
 start=(4,0,2,3)
 goals={2:8,4:4}
 first=walk(start,goals,5,1)
 print(list(map(len,first)))
 for s,v in first[-1].items():
   t=walk(s,goals)[-1]
   if s in t:
     print('found',s,v,t[s])
     break
 for s in (I,G):
   a=walk(s,goals)
   print('from',s,list(map(len,a)),a[-1].get(s))


@ft.lru_cache(None)
def event(g,j):
 u,w,h=go(norm(j),g[:1]);q=(u<<19)|g[1]
 m,b=paths(q,w+19,12)
 if m<20:return 5
 v=(evo(q,12)&((1<<m)-1))^(1<<19)
 y,z,r=go(evo(v,1)&((1<<(m-2))-1),[W],m-2)
 return 5 if z<20 else val(y&1048575)
def flipstats():
 a,b=Counter(),{}
 for s in ALL:
   for (out,lit),g in perm_steps(s).items():
     if lit not in (8,4):continue
     t=tuple(event(g,j) for j in s)
     u=tuple(out.index(x)if x in out else 5 for x in t)
     a[lit,u]+=1;b.setdefault((lit,u),(g,s,out))
 for lit in (8,4):
   c=lit.bit_length()-1
   print('total',lit,sum(n for (j,u),n in a.items()if j==lit))
   print('candidates',[(u,n,b[j,u])for (j,u),n in a.items()if j==lit and u[c]==c-2 and u[c-2]==c][:5])
def few(init=(4,0,2,3),goals={2:8,4:4}):
 first=walk(init,goals,5,1)
 results=[]
 for s,v in first[-1].items():
   t=walk(s,goals)[-1]
   if s in t:
    cost=sum((k not in BASE.get(g,())) for g,k in set((g,j)for st,w in ((init,v),(s,t[s]))for g in w for j in range(5))) 
    results.append((cost,s,v,t[s]))
 return sorted(results)


def splitstep(src,i,required='all'):
 for (out,lit),g in perm_steps(src).items():
   if i not in (2,4):
    yield out,g
    continue
   c=3 if i==2 else 2
   if lit!=1<<c:continue
   if required=='all':yield out,g;continue
   j=event(g,src[c]);k=event(g,src[c-2])
   if required=='flip' and (j!=out[c-2] or k!=out[c]):continue
   if required=='drop' and j!=out[c-2]:continue
   if required=='any' and j not in (out[c-2],out[c-3 if c==3 else 1]):continue
   yield out,g
def frontwalk(src,at=1,req=('flip','flip')):
 from collections import defaultdict
 layer=[{src:()}]
 for i in range(at,5):
   m={}
   for s,path in layer[-1].items():
     for out,g in splitstep(s,i,req[i==4]):
       m.setdefault(out,path+(g,))
   layer.append(m)
 return layer
def tryflip():
 init=(4,0,2,3)
 for r in itertools.product(('flip','drop','any','all'),repeat=2):
   layer=frontwalk(init,1,r)
   succ={s:(w,frontwalk(s,0,r)[-1])for s,w in layer[-1].items()}
   loops=[(s,v,w[s])for s,(v,w)in succ.items()if s in w]
   print(r,list(map(len,layer)),len(loops),loops[:1])

