import functools as ft
P=(78,238,26,50,178)
N=12
S=1097
W=153202
def norm(j):return S+(P[j]<<N)
def start(j):return norm(j//2)+(2048 if j&1 else 0)
def evo(x,n):
 for _ in range(n):x^=(x>>1)|(x>>2)
 return x
def loss(v):
 d=6
 for i in range(1,64):
  a=evo(v+(i<<6),3)^evo(v,3)
  d=min(d,(a&-a).bit_length()-1)
 return 6-d
L=list(map(loss,range(64)))
def paths(z,w,n=13):
 d=[(0,'')]*(n+1);d[0]=(w,'');a=z
 for j in range(n):
  m,s=d[j]
  if m==0:continue
  if j+3<=n and m>=6:d[j+3]=max(d[j+3],(m-L[(a>>(m-6))&63],s+'3'))
  if m>=2:d[j+1]=max(d[j+1],(m-2,s+'1'))
  a=evo(a,1)
 return d[n]
def go(x,qs,w=20,edit=False,debug=False):
 out=[]
 for j,q in enumerate(qs):
  z=(x<<19)|q
  if edit and not j:
   z=evo(z,8)^(1<<22)
   w0,p=paths(z,w+3,5)
   x=evo(z,5)
  else:
   w0,p=paths(z,w+19)
   x=evo(z,13)
  w=w0
  assert w>=1
  out.append((w,p))
  x=x&((1<<w)-1)
  if debug: print(q,w,p, x&1048575)
 return x,w,out
def val(z):
 return next((i for i in range(5) if z==norm(i)),5)
def turn(x,edit=False,debug=False):
 y,w,b=go(x,[W]*3,20,edit,debug)
 lamp=(evo((x<<19)|W,8)>>22)&1
 return lamp, val(y&1048575),w,b
def exits(lines):
 for l in open(lines):
  a,b=l.split('|')
  k,*g=map(int,a.split())
  if k not in (7,11,13,14,15):continue
  labels=[]
  for j in range(5):
   y,w,d=go(norm(j),g)
   v=(y&1048575)
   labels.append(next((k for k in range(4) if w>=20 and v==start(k)),5))
  yield tuple(g),tuple(labels)
if __name__=='__main__':
 for p in [start(j) for j in range(4)]+[norm(j) for j in range(5)]:
  print(p,turn(p),turn(p,True))
 for g,l in list(exits('pitchsurf.out'))[:18]:print(len(g),l)

def operations():
 ops={(W,):tuple([1,2,3,4,0])}
 for l in open("pitchmaps0.out"):
  if '|' in l:continue
  k,x,a,b,s,z=l.split()
  if int(z)<3:continue
  g=(int(a),int(b))+(W,)*int(k)
  ops[g]=tuple(map(int,s))
 return ops
def solve(all_ops,exitcases,limit=30):
 ops={};
 for k,a in all_ops.items():
  if a not in ops or len(ops[a])>len(k):ops[a]=k
 targets={tuple(2*(q^(b&t))+(b&(q==r)) for b in (0,1) for q in (0,1)):(r,t) for r in range(2) for t in range(2)}
 initial=(0,1,2,3)
 layer=[{}for _ in range(limit+1)]
 layer[0][initial]=()
 found={}
 for n,states in enumerate(layer):
  for s,g in states.items():
   for a,k in ops.items():
    if n+len(k)>limit:continue
    y=tuple(a[j] for j in s)
    if 5 in y or len(set(y))<3:continue
    layer[n+len(k)].setdefault(y,g+k)
   for k,a in exitcases:
    if n+len(k)>limit or (limit-n-len(k))%5: continue
    p=tuple(a[j]for j in s)
    if p in targets:
     key=targets[p]
     prev=found.setdefault(key,(1000,))
     if prev[0]>n+len(k):found[key]=(n+len(k),p,s,g,k)
 return found
CODES=[
 [152104,268076,153202,335486,512740,147385,357246,368919,153519,273147,361555,140436,24232,335262,368609],
 [153490,212080,153202,153202,335486,512740,147385,357246,368919,216154,434857,368204,284538,435322,455822],
 [151769,66314,153202,153202,335486,512740,147385,357246,368919,216154,434857,368204,284538,435322,455822],
 [152117,88974,153202,335486,512740,147385,357246,368919,216154,153277,488545,491625,105298,94238,368609]]
def closure(r,t,q,b):
 return start(2*(q^(b&t))+(b&(q==r)))
def table():
 for i,code in enumerate(CODES):
  for q in range(2):
   for b in range(2):
    x,w,v=go(norm(q+2*b),code)
    assert w>=20 and (x&1048575)==closure(i//2,i%2,q,b),(i,q,b,w,x&1048575)
    yield v
def plans():
 return list(table())
def render(v):return str(v).replace("'","\"")
def listing(xs,sep=",\n  "):
 return "[\n  "+sep.join(xs)+"]"

