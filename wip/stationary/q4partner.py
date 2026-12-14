import sys
sys.path[:0]=['mixer','lifetime','sampled']
import quick_sample as sm
import quick_mixer as mx
from q4table import *
from q4counter import *
Roots=[set()for i in range(4)]
for l in open('q4deep.txt'):
 j,t,v,x=map(int,l.split())
 if t==0 and j==-4:Roots[v].add(x)
width=[20,20,27,27]
def nextw(S,a,w,z):
 return {((2*(x+(u<<w))+a)^((x+(u<<w))|((x+(u<<w))>>1)))&((1<<z)-1) for x in S for u in (0,1)}
def rotation():
 T=[[S]for S in Roots]
 for i in range(8):
  for j,L in enumerate(T):
   w=width[j];c=(7>>(i%4))&1;S=L[-1]
   assert c or all(x&1==0 for x in S)
   assert all(x%32!=16 for x in S)
   T[j].append(nextw(S,c,w,w))
 for j,Y in enumerate(T):
  assert Y[4]==Roots[j^1] and Y[8]==Roots[j]
 return T
def run(a,n,c,q):
 T=[[S]for S in Roots]
 w=width[:]
 for i in range(1,n+121):
  if i>n:
   z=(i-n-1+11)%15
   c|=((11775>>z)&1)<<(i-1)
   q|=((4096>>z)&1)<<(i-1)
  for j,L in enumerate(T):
   S=L[-1]
   b=c>>(i-1)&1;d=q>>(i-1)&1
   assert b or all(x&1==d for x in S)
   if any(x%32==16 for x in S):return
   v=max(16,w[j]-1)
   Y=nextw(S,b,w[j],v);w[j]=v;L.append(Y)
  if i>=n and (i-n)%15==0:
   k=(i-n)//15
   if all(L[-1]<=sm.KEYS[(a>>j&1)^(k&1)]for j,L in enumerate(T)):
    return a^(15 if k&1 else 0),i,c,q,T
def collect(files):
 best={}
 for f in files:
  for j,t,a,n,c,q,m in groups(f):
   if j!=-4 or t:continue
   P=run(a,n,c,q)
   if not P:continue
   g,i,u,v,T=P
   score=(sum(len(S)for L in T for S in L),i,max(len(S)for L in T for S in L))
   if g in best and score>=best[g][0]:continue
   best[g]=(score,a,n,c,q,P)
 return best
if __name__=='__main__':
 Y=rotation()
 print([[(len(S),fixed(S,5))for S in L[:4]]for L in Y])
 for g,(s,a,n,c,q,P) in sorted(collect(['mdeep32.log','mdeep36.log']).items()):print(g,s,a,n,c,q,flush=True)
