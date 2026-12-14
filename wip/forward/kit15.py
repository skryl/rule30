from full15 import *
C=('002','020','202','212','221')
A='001101100101111001011100011';B='000011110011100110110010011'
D='020';W=(A,B)
def act(w,show=False,subset=True):
 tr=[]
 for s in C:
  t,h,y=val(w,s)
  if show:print(s,t,h,y)
  if t!=D or len(h)!=1 or not h.issubset(C):return None
  tr.append(C.index(next(iter(h))))
 return tuple(tr)
def nearby(n):
 for k in range(1,n+1):
  for w in W:
   for j in itertools.combinations(range(len(w)),k):
    h=''.join(str(int(x)^(i in j))for i,x in enumerate(w))
    y=act(h)
    if y is not None:print(h,j,y,len(set(y)),flush=True)
if __name__=='__main__':
 for w in W:
  print(w);print(act(w,True))
 nearby(int(sys.argv[1])if len(sys.argv)>1 else 1)
