import re
def compose(x,y):return ''.join(y[int(i)]for i in x)
def close(O):
 D={'0123':''};L=['0123']
 for x in L:
  for op,y in O.items():
   z=compose(x,y)
   if z in D:continue
   D[z]=D[x]+op;L.append(z)
 return D
def extract(name):
 D={}
 for l in open(name):
  if not l.startswith('ok'):continue
  n=l.split()[1]
  U,V=re.findall(r'\[([\d, ]+)\]',l)
  R=list(map(int,U.split(', ')));d=R[6]
  D[n]=(R,''.join(str((d+int(c))%4)for c in n))
 return D
if __name__=='__main__':
 Q=extract('qproof11d.log')
 print(Q)
 import itertools
 for i in range(1,min(4,len(Q))+1):
  for s in itertools.combinations(Q,i):
   D=close({'0':'1230',**{str(j+1):Q[n][1]for j,n in enumerate(s)}})
   print(s,len(D),max(map(len,D.values())))
