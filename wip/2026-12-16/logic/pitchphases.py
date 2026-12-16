from pitchdouble import *
CONTACTS={}
for line in open("pitchduos.out"):
 a,b=line.split('|')
 d,off,j,mask,miss,v,vf,perm,vals=a.split()
 g=tuple(map(int,b.split()))
 CONTACTS[int(d),int(off),g,int(j),int(miss)]=tuple(map(int,perm))
def phases():
 for l in open("pitchduos.log"):
   left,right=l.strip().split(" -> ")
   d,x=map(int,left.split(':')[0].split())
   yield d,x
def induced(h,d,x):
 return (h+(d+8)//13,(d+8)%13,x+6*((d+8)//13))
@ft.lru_cache(None)
def matrix(g,j,s):
 a=norm(s);w=20
 for r in g[:j]:a,w,_=go(a,[r],w)
 return (a<<19)|g[j],w+19
@ft.lru_cache(None)
def look(g,j,s,d):
 z,w=matrix(g,j,s)
 n,p=paths(z,w,d)
 return evo(z,d),n
@ft.lru_cache(None)
def tests(g,j,states,d,x):
 k=30+x-d
 if k<0:return None
 lit=[]
 for s in states:
  value,width=look(g,j,s,d)
  if k>=width:return None
  if (value>>k)&1:lit.append(s)
 return tuple(lit)
@ft.lru_cache(None)
def filter_edges(d,x,c):
 E={}
 for g,t,states,obs in edges():
  miss=10-sum(states)
  dest=10-sum(t[k]for k in states)
  for offset in range(3):
   pin=[]
   lamp=[]
   for i in range(len(g)):
    if (i+offset)%3==c:pin.append((i,tests(g,i,states,d,x)))
    j,d1,x1=induced(c,d,x)
    if (i+offset)%3==j%3:lamp.append((i,tests(g,i,states,d1,x1)))
   if any(v is None for i,v in pin):continue
   E.setdefault(offset,[]).append((g,t,miss,dest,pin,lamp))
 return E
@ft.lru_cache(None)
def behavior(d,x,c,n,m,goal=15):
 V=[]
 for g,t,miss,dest,pin,lamp in filter_edges(d,x,c).get(n%3,[]):
  if n+len(g)>goal:continue
  adapters=[]
  ok=True
  for i,v in pin:
   if n+i==c and m=='gate':
     P=CONTACTS.get((d,x,g,i,miss))
     if P is None:ok=False;break
     adapters.append((v,P))
   elif v:ok=False;break
  if not ok:continue
  j,d1,x1=induced(c,d,x)
  for i,v in lamp:
   if n+i==j+6 and v!=():ok=False;break
   if n+i==j+12:
    if m=='quiet':
      if v!=():ok=False;break
    else:
      P=CONTACTS.get((d1,x1,g,i,miss))
      if P is None:ok=False;break
      adapters.append((v,P))
  if not ok:continue
  V.append((g,t,miss,dest,adapters))
 return V
def holes(d,x,c,mode):
 stage=[set()for _ in range(16)]
 stage[0]={(i,i)for i in range(5)}
 for j in range(15):
   if not stage[j]:continue
   for g,t,mi,de,inv in behavior(d,x,c,j,mode):
     for a,b in stage[j]:
       if b==mi: stage[j+len(g)].add((a,de))
 return stage
if __name__=='__main__':
 for d,x in phases():
  for c in range(3-((d+8)//13)):
   stats=[]
   for m in ("quiet","live","gate"):
     S=holes(d,x,c,m)
     stats.append((len(S[-1]),max(j for j in range(16)if S[j])))
   print((d,x,c),stats,flush=True)
  behavior.cache_clear()
  filter_edges.cache_clear()
  tests.cache_clear()
  look.cache_clear()

@ft.lru_cache(None)
def variants(d,x,c,m):
 raw={}
 for n in range(15):
   tab=defaultdict(dict)
   for g,t,mi,de,flags in behavior(d,x,c,n,m):
    for s in itertools.permutations([i for i in range(5)if i!=mi],4):
      if all(set(s[2:])==set(mark) and tuple(inv[i]for i in s)==s[2:]+s[:2] for mark,inv in flags):
        out=tuple(t[i]for i in s)
        tab[s].setdefault((len(g),out),g)
   raw[n]=tab
 paths=[defaultdict(dict)for _ in range(16)]
 for s in ALL:paths[0][s][s]=()
 for n in range(15):
   for a,bs in paths[n].items():
    for s,word in bs.items():
      for (l,out),g in raw[n][s].items():
        paths[n+l][a].setdefault(out,word+g)
 return paths[15]
def tryvariants(d,x,c):
 quiet,live,gate=G=[variants(d,x,c,m)for m in ("quiet","live","gate")]
 print((d,x,c),*(f"{len(g)}x{sum(map(len,g.values()))} loop {sum(s in v for s,v in g.items())}"for g in G))
 print("gate",list(gate.items())[:2])
 print("live",list(live.items())[:2])
 print("quiet loops", [s for s,v in quiet.items()if s in v][:8])
 print("match",sum(t in live for s in gate for t in gate[s]),sum(t in live for s in live for t in live[s]))
 for s in gate:
  for t in gate[s]:
   if t in live and t in live[t]:
    print("HIT",s,t,gate[s][t],live[t][t]);return

