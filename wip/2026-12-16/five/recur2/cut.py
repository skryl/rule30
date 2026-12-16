import sys,os,re,glob
from collections import defaultdict
from itertools import product
sys.path.extend(['../recurrent','/tmp/dec15-aperture/bobbin/forever'])
from bfs import advance
from parsecycle import states,block
def sig(w):return tuple(map(int,w))
def txt(w):return ''.join(map(str,w))
def act(p,w):
 c=''
 for x in p:
  q,y=advance(int(x),sig(w));c+=str(q);w=txt(y)
 return c,w
def rotate(p,j=1):return p[j:]+p[:j]
def canonical(p):return min(rotate(p,j) for j in range(len(p)))
def primitive(p):return next(p[:j]for j in range(1,len(p)+1)if p[:j]*(len(p)//j)==p)
def tests():
 for m in [4,6,7]:
  for l in open('../recurrent/lp'+str(m)):
   if not l.startswith('path '):continue
   parts=l.split()[1:];p=parts[0];w=''.join(x[1:-2]for x in parts[1::2]);yield p,w
 for name in glob.glob('/tmp/dec15-aperture/bobbin/forever/d*.log'):
  for j,k,d,p,w in states(name):
   if d>1: continue
   yield block(j,p,w)
def spans(p,w):
 y='';q=p;m=0;o=p
 for i,d in enumerate(w):
  q,v=act(q,d);y+=v
  if len(y)==i+1:
   yield o,q,w[m:i+1]
   m=i+1;o=q
 assert y==w
 assert q==rotate(p)
def pairs():
 seen=set()
 for p,w in tests():
  for a,b,x in spans(p,w):
   for _ in a:
    if (a,b,x) in seen: break
    seen.add((a,b,x))
    yield a,b,x
    x=txt(advance(int(a[0]),sig(x))[1])
    a=rotate(a);b=rotate(b)
if __name__=='__main__':
 g=defaultdict(list);allp=set()
 for a,b,x in pairs():
  g[x].append((a,b));allp.add(a)
 print('origins',len(allp),len(g))
 for x,row in sorted(g.items(),key=lambda b:len(b[0])):
  if len(row)>1:print('multi',x[:45],len(row),row[:5])
 print('short')
 for x,row in sorted(g.items(),key=lambda b:len(b[0])):
  if len(x)<=4:print(x,len(row),row[:3])
