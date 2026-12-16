import sys
sys.path.insert(0,'..')
from forward_loom_bobbin_gear import W,TABLE,PHASES
def stage(i):return ''.join(W[(i-j)%4]for j in range(4))
def cursor(i):
 x=stage(i);p=PHASES[i];v=[0]
 for j,c in enumerate(x):
  v.append(v[-1]+(0 if c=='0'else len(TABLE[(j+p)%5])))
 return v
def probes(i,m=2,c=1,e=1):
 u=stage(i);p=PHASES[i];q=PHASES[(i+1)%4]
 shifts=sorted(set([0,5*c,5*e,5*(c+e)]));V=cursor(i)
 for a in range(shifts[-1],len(u)-1):
  if (p+a)%5!=3:continue
  w=''.join(u[a-b]for b in shifts)
  if w in ('000','111','0000','1111'): continue
  start=[V[a-b]+b for b in shifts]
  if len(set(start))>1:continue
  for d in range(1,22):
   if a+d>=len(u):break
   if len(set(u[a-b+1:a-b+d+1]for b in shifts))!=1:break
   if u[a+d]=='0':continue
   r=(p+a+d)%5
   z=[V[a-b+d]+b for b in shifts]
   assert len(set(z))==2
   loc=tuple(tuple((q+h+l)%5 for l,c in enumerate(TABLE[r])if c=='1')for h in z)
   yield a,w,d,u[a+1:a+d+1],r,z,loc
if __name__=='__main__':
 for c,e in [(1,1),(1,2)]:
  for i in range(4):
   A=list(probes(i,c=c,e=e));print(i,c,e,'hits',len(A))
   for x in A:
    if 3 in x[-1][-1]or 4 in x[-1][-1] or 3 in x[-1][0]or 4 in x[-1][0]:print(x)
