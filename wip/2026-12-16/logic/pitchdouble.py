from pitchpair import *
GATES=(2,3,0,4)
GATE_MAP=(0,3,2,1)
GATE_PRE=(152897,439978)
DOOR=(156745,1008713,40009,253001)
SEED=(start(0),start(2),start(1),start(3))
ALL=tuple(itertools.permutations(range(5),4))
@ft.lru_cache(None)
def edges():
 V=[]
 for g,t in maps():
  observations={}
  for j in range(5):
   a=norm(j);w=20
   for h,u in enumerate(g):
    pin=(a>>11)&1 if w>11 else 2
    lamp=(evo((a<<19)|u,8)>>22)&1 if w>=20 else 2
    observations[j,h]=pin,lamp
    a,w,_=go(a,[u],w)
  for miss in range(5):
   states=tuple(s for s in range(5)if s!=miss)
   if 5 in [t[s]for s in states] or len(set(t[s]for s in states))<4:continue
   V.append((g,t,states,observations))
 return V
@ft.lru_cache(None)
def lampops():
 L=[]
 for ok,bridge,act,alt,(count,g,t,j,miss,pins,lamps,widths) in edits(8):
  if ok!=4 or not bridge:continue
  for s in itertools.permutations(act,4):
    if tuple(lamps[q]for q in s)!=(0,0,1,1):continue
    if tuple(alt[act.index(q)]for q in s)!=s[2:]+s[:2]:continue
    L.append((g,t,s,j))
 return L
@ft.lru_cache(None)
def graph(n,mode="live",end=15):
 m=defaultdict(dict)
 if mode=="live" and n<=12:
   for g,t,s,j in lampops():
    if n+j==12 and n+len(g)<=end:
     if all(go(norm(q),g[:k])[0]&2048==0 for q in s for k in range(len(g)) if (n+k)%3==0):
      m[s][tuple(t[k]for k in s),len(g)]=g
 for g,t,states,obs in edges():
  l=len(g)
  if n+l>end:continue
  if mode!="free":
   if mode=="live" and n<=12<n+l:continue
   if any(obs[q,k][0] for k in range(l)if (n+k)%3==0 for q in states):continue
   if any(obs[q,k][1] for k in range(l)if n+k in (6,12) for q in states):continue
  for s in itertools.permutations(states,4):
   m[s].setdefault((tuple(t[k]for k in s),l),g)
 return m
@ft.lru_cache(None)
def full(initial,at,mode,end):
 buf=[{}for _ in range(end+1)]
 buf[at][initial]=()
 for n in range(at,end):
  if not buf[n]:continue
  rules=graph(n,mode,end)
  for st,g in buf[n].items():
    for (u,l),h in rules[st].items():
      buf[n+l].setdefault(u,g+h)
 return buf[-1]
def find():
 first=full((1,2,3,4),1,"live",15)
 gate=full(GATE_MAP,3,"live",15)
 print("before",len(first),len(gate),flush=True)
 for I in sorted(set(first)&set(gate)):
   live=full(I,0,"live",15)
   if I not in live:continue
   quiet=full(I,0,"quiet",15)
   if I not in quiet:continue
   dock=full(I,0,"free",13)
   if GATES not in dock or (GATES[0],GATES[2],GATES[1],GATES[3])not in dock:continue
   return dict(core=I, start=(W,)+first[I],gate=(W,)*3+gate[I],live=live[I],quiet=quiet[I],hold=(W,)*15,
      same=dock[GATES]+GATE_PRE,swap=dock[GATES[0],GATES[2],GATES[1],GATES[3]]+GATE_PRE)
if __name__=='__main__':print(find())
import ast
GUARD=ast.literal_eval(open('pitchdouble.log').readlines()[-1]) if __name__!='__main__' else {}
def verify():
 core=tuple(norm(s)for s in GUARD["core"])
 for kind,g in list(GUARD.items())[1:]:
  print(kind)
  for j in range(4):
    a=(SEED if kind=='start'else DOOR if kind=='gate'else core)[j]
    y,w,h=go(a,g)
    dest=DOOR[j] if kind=='same' else DOOR[(j%2)*2+j//2] if kind=='swap' else core[j]
    assert y&1048575==dest and w>=20,(kind,j,y,w,dest)
    if kind in ('same','swap','hold'):continue
    trace=[]
    for t in range(5):
      x,u,_=go(a,g[:3*t])
      z=(x<<19)|g[3*t]
      trace.append((x&1048575,u,(x>>11)&1,(evo(z,8)>>22)&1))
      if t==4 and kind!='quiet':
        z0=(x&1048575)<<19|g[3*t]
        early,p=paths(z0,39,8)
        rev=evo(z0,8)^(1<<22)
        late,p2=paths(rev,early,5)
        end,ew,bds=go(evo(rev,5),g[3*t+1:],late)
        print('change',early,p,late,p2,bds,ew,end&1048575)
        assert ew>=20 and end&1048575==core[j^2]
    print(j,trace)

CORE=tuple(norm(s) for s in GUARD['core']) if GUARD else ()
ROLL=(152112,63047,153202,153202,153202,152100,170114,153202,153202,153202,153357,218501,153202,153202,153202)
GROUPS=[GUARD[x]for x in ['start','gate','live','quiet']]if GUARD else []
ENDINGS=[GUARD['hold'],ROLL,GUARD['same'],GUARD['swap']]if GUARD else []
def grid(xs):
 return listing([str(list(x))for x in xs])
def origin(j,u):
 return (SEED if j==0 else DOOR if j==1 else CORE)[u]
def normalPlans():
 for j,g in enumerate(GROUPS):
  for u in range(4):
    x=origin(j,u)
    y,w,h=go(x,g)
    assert y&1048575==CORE[u] and w>=20
    yield h
def endingPlans():
 for j,g in enumerate(ENDINGS):
  for u in range(4):
    x=CORE[u]
    y,w,h=go(x,g)
    target=(CORE if j<2 else DOOR)[u if j%2==0 else (u%2)*2+u//2]
    assert y&1048575==target and w>=20
    yield h
def profile():
 for j,g in enumerate(GROUPS):
  for u in range(4):
    x=origin(j,u)
    yield tuple(go(x,g[:3*i])[0]&1048575 for i in range(5))

def channels(delta=3,phase=8):
 for line in open("pitchduos.out"):
  a,b=line.split('|')
  d,off,j,mask,miss,v,vf,perm,vals=a.split()
  if int(d)!=phase or int(off)!=delta:continue
  miss=int(miss);j=int(j);mask=int(mask)
  g=tuple(map(int,b.split()));f=tuple(map(int,vals))
  states=tuple(i for i in range(5)if i!=miss)
  x=[];w=[];after=[]
  for s in states:
    a,r,_=go(norm(s),g[:j]);x.append(a);w.append(r)
    z=(a<<19)|g[j]
    width,p=paths(z,r+19,8)
    y=evo(z,8)
    after.append((y,width))
  pin=''.join(str((a>>(11+delta))&1)for a in x)
  lamp=''.join(str(y>>(22+delta)&1)if width>=23+delta else'?'for y,width in after)
  yield g,j,miss,pin,lamp,w,tuple(x),tuple(map(int,perm)),f

