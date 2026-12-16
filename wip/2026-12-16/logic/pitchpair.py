from pitchproof import *
from collections import Counter,defaultdict
import itertools
def maps():
 for g,t in operations().items():
  if len(set(t)-{5})>=4:yield g,t
def pairs(signals):
 for g,t in maps():
  N=len(g)
  ys=[]
  for s in range(5):
   a=norm(s);w=20
   track=[]
   for i in range(N):
    pin=(a>>11)&1 if w>11 else 2
    lamp=(evo((a<<19)|g[i],8)>>22)&1 if w>=20 else 2
    track.append((pin,lamp,w))
    a,w,_=go(a,[g[i]],w)
   ys.append(track)
  for j in range(N):
   pins=tuple(y[j][0]for y in ys)
   lamps=tuple(y[j][1]for y in ys)
   widths=tuple(y[j][2]for y in ys)
   for miss in range(5):
    a=[s for s in range(5) if s!=miss]
    if 5 in [t[s]for s in a]or len(set(t[s]for s in a))<4:continue
    if 2 in [pins[s]for s in a]:continue
    if 2 in [lamps[s]for s in a]:continue
    count=(sum(pins[s]for s in a),sum(lamps[s]for s in a))
    if count in signals:yield count,g,t,j,miss,pins,lamps,widths
if __name__=='__main__':
 print(Counter(len(g) for g,t in maps()))
 c=list(pairs([(0,2),(2,0),(0,0),(0,1)]))
 print(Counter((v[0],v[3])for v in c))
 for t in [(0,2),(2,0)]:print([v for v in c if v[0]==t][:8])

def edits(flip=8):
 for count,g,t,j,miss,pins,lamps,widths in pairs([(0,2)if flip else (2,0)]):
  N=len(g)
  if j==0:continue
  G=list(g)
  val0=lamps if flip else pins
  act=[s for s in range(5)if s!=miss]
  outputs={}
  for s in act:
    a,w,_=go(norm(s),G[:j])
    if flip:
     z=evo((a<<19)|G[j],8)^(1<<22)
     v,p=paths((a<<19)|G[j],w+19,8)
     u,d=paths(z,v,5)
     b,f,_=go(evo(z,5),G[j+1:],u)
    else:b,f,_=go(a^2048,G[j:],w)
    outputs[s]=val(b&1048575)if f>=20 else 5
  inv={t[s]:s for s in act}
  alt=tuple(inv.get(outputs[s],5)for s in act)
  ok=sum(val0[s]!=val0[z]for s,z in zip(act,alt)if z<5)
  bridge=all(alt[act.index(z)]==s if z!=5 else False for s,z in zip(act,alt))
  yield ok,bridge,tuple(act),alt,(count,g,t,j,miss,pins,lamps,widths)

