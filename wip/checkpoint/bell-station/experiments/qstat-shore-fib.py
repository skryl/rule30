exec(open('qstat-shore-drop.py').read().rsplit('if __name__',1)[0].replace('return i,n','return i,n,at'))
exec(open('qstat-shore-walk.py').read().rsplit('if __name__',1)[0].replace('return i,n','return i,n,at').replace('if c!=b:', 'if c<b:').replace('for j in range(c):','for j in range(b):').replace('p=V>>(c-j-1)','p=V>>(b-j-1)').replace('a=C[0][0]','a=C[0][0] if c==b else frozenset(range(1<<k))'))
from random import Random
from functools import lru_cache

def prep(key,k=5):
 w=[(int(x),int(y))for x,y in zip(key[::2],key[1::2])];T=len(w)
 i,n,at=left(w,k,False)
 # endpoint = -1 at tick 0, local bit L at -1-k= at(0,k).
 R=sum(at(0,j)<<(240-j)for j in range(241)); y=R
 for _ in range(T):y^=(y>>1)|(y>>2)
 assert ((R>>T)^y)&((1<<(241-2*T))-1)==0,(key,n)
 return R,n,i
T=13
J=1<<(T+1)
@lru_cache(None)
def gates(P):
 # low T+1 cells P[-14,-1], range -1 comparison at t=1..13,
 # all-zero input determines expected relative to other packets.
 R=[]
 for x in range(1<<T):
  y=P|(x<<(T+1));w=0
  for t in range(1,T+1):
   y^=(y>>1)|(y>>2)
   w=(w<<1)|((y>>(T-t))&1)
  R.append(w)
 return R

def gate_data(R,q):
 P=(R>>q)&(J-1);x=0 if not q else (R&((1<<q)-1))
 D=gates(P);w=D[x&((1<<T)-1)]
 fires=[int(z!=w)for z in D];L=T
 while L>0 and fires[:1<<(L-1)]==fires[1<<(L-1):1<<L]:L-=1
 return P,x,w,L,fires[:1<<L],D

def gen(k=5,qmax=10):
 seen=set()
 for line in open(f'qstat-shore-drop{k}.txt'):
  if not line.startswith('found'):continue
  key=line.split()[-1];R,n,i=prep(key,k)
  if n==2:continue
  for q in range(1,qmax+1):
   ck=(R>>q)&0xffffffff
   if ck in seen:continue
   seen.add(ck)
   yield key,n,i,q,*gate_data(R,q)

def desc(k=5,qmax=7):
 B=Counter();cnt=0
 for key,n,i,q,P,x,w,L,f,D in gen(k,qmax):
  H=sum(f);B[(L,min(H,(1<<L)-H))]+=1;cnt+=1
  if L<=3 and H:
   print('gate',key,n,i,'cut',q,'P',hex(P),'x',hex(x),'e',hex(w),'L',L,'hits',f,flush=True)
 print('total',cnt,'leaders',B.most_common(20))
if __name__=='__main__':desc(int(sys.argv[1]))
