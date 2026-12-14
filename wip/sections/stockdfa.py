from phasesingle import *
def masks(p):
 t=2**p-1
 return [sum(S(j+11*u)<<u for u in range(p)) for j in range(101)]
def nexts(a,b,p):
 t=(1<<p)-1
 z=a|b
 if z.bit_count()&1:return []
 r=1
 while r<p:z^=(z<<r)&t;r*=2
 z=z<<1&t
 return [z,z^t]
def dfa(p=101,N=250,cap=300000):
 w=masks(p);t=(1<<p)-1
 a=w[0]^t;b=w[1]
 todo={(a,b):0};hist=set()
 for n in range(N):
  q=(-n)%101
  if n%20==0:print(n,len(todo),len(hist))
  if (w[q],w[(q+1)%101]) in todo:
   print('return',n,hex(todo[w[q],w[(q+1)%101]]));return
  tmp={}
  for (a,b),u in todo.items():
   for v in nexts(a,b,p):
    if (v,a,q) in hist:continue
    hist.add((v,a,q));tmp[v,a]=(u<<1)|(v&1)
  todo=tmp
  if not todo or len(todo)>cap:break
 print('end',n,len(todo),len(hist))
if __name__=='__main__':
 for r in [1,2,4,8,16]:dfa(101*r,400)
