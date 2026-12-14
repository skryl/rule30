from relay14 import *
S=tuple(product(range(3),repeat=3))
def split(s,w):
 y=[]
 for x in w:
  s=tick(s,int(x));y.append(int(s[2]==2))
 return s,tuple(y)
def rows(w,all=False):
 g={}
 for s in S:
  t,y=split(s,w)
  R=set(split(u,y)[0]for u in S)
  if all or len(R)==1:g[s]=t,R,y
 return g
if __name__=='__main__':
 for w in ['0','1','10','1010111010100010001000100','10110101100110110']:
  g=rows(w)
  print(w,len(g),len(set(t for t,r,y in g.values())))
  if len(g)<=27 and g:
   seen=set()
   for t,r,y in g.values():
    if t not in seen:print(t,r,''.join(map(str,y)))
    seen.add(t)
