from pitchlogic import *
K=(2,4,1,3)
L0=(4,0,2,3)
HEAD=PGATE[:3]
OPEN=frontwalk(L0,1,('all','flip'))[-1][K]
LIVE=frontwalk(K,0,('drop','flip'))[-1][K]
PREFIX=(HEAD,)+OPEN
QUIET=tuple(PQUIET[i:i+3]for i in range(0,15,3))
ALPHA={**masks,(152899,494063,W):31}
@ft.lru_cache(None)
def plans():return closed(route(K,ALPHA,10)[-1])
KEYS=[(tuple(g)+(W,),val(z))for g,z in ORIGINAL]
def labels(s,program):
 for g in program:
   t,p,v=tab()[g]
   yield g,s
   s=tuple(t[j]for j in s)
def extend():
 extra=[((152899,494063,W),0)]
 for src,tr in ((L0,OPEN),(K,LIVE)):
  for g,s in labels(src,tr):
   for j in s:
    if(g,j)not in KEYS+extra:extra.append((g,j))
 return extra
EXTRA=extend()
ALL_KEYS=KEYS+EXTRA
CMDS=list(dict.fromkeys(g for g,j in ALL_KEYS))
def encode(program):return [CMDS.index(g)for g in program]
def keys():
 print('EXTRA',EXTRA)
 print('CMDS',CMDS)
 print('prefix',encode(PREFIX),'live',encode(LIVE),'quiet',encode(QUIET))
 p=plans()
 print('maps',len(p),'ops',sorted(set(i for g in p.values()for i in encode(g))))
 for s,tr in ((L0,OPEN),(K,LIVE)):
   for g,v in labels(s,tr):
    print(CMDS.index(g),v,tuple(ALL_KEYS.index((g,j))for j in v))
def cell(e):
 g,j=e
 a,b,w=g
 y,v,h=go(norm(j),g,20)
 z,ww,_=go(norm(j),g[:1]);q=(z<<19)|b
 n,s=paths(q,ww+19,4);m,t=paths(q,ww+19,12)
 assert v>=20 and y&MASK==norm(opcase(g,j)[0]) and n>=28 and m>=20
 return f'⟨{norm(j)}, {a}, {b}, {y&MASK}, {n}, "{s}", {m}, "{t}", {render(h)}⟩'
def edge(g,j):
 if (g,j)not in ALL_KEYS:return '⟨false,0,0,false,false⟩'
 i=ALL_KEYS.index((g,j));r,p,b=opcase(g,j)
 return '⟨true,'+f'{i},{r},{str(bool(p)).lower()},{str(bool(b)).lower()}⟩'
def assignment(n):
 return tuple((n>>(2*j))&3 for j in range(4))
def lookup(n):
 return encode(plans()[assignment(n)])
if __name__=='__main__':
 keys()
 for k in EXTRA:cell(k)

