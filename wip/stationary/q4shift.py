from q4counter import *
def init(d,v,t,r=0):
 if r<0:raise ValueError
 A=T[(t+4*v)%8]
 shift=7*r-d
 if shift>=0:return {(fill(d+1,shift,t)|(x<<shift))&65535 for x in A}
 else:return {(x>>-shift)|(u<<(16+shift))for x in A for u in range(1<<-shift)}
def evolve(S,d,t):
 c=BB[t%4][d%7];q=BB[t%4][(d+1)%7]
 assert c or all(x&1==q for x in S)
 V=set()
 for x in S:
  y=((x*2+c)^(x|x>>1))&65535
  V.add(y)
  if not x&32768:V.add(y^32768)
 return V
def phases(d):
 if d<0:return [[init(d,v,t,r)for r in(0,1)for v in (0,1)]for t in range(8)]
 Y=[init(d,v,0,0)for v in(0,1)]
 for t in range(80):Y=[evolve(S,d,t)for S in Y]
 U=[Y]
 for t in range(8):U.append([evolve(S,d,t)for S in U[-1]])
 assert U[-1]==U[0]
 return [Z+[init(d,v,t,1) for v in (0,1)] for t,Z in enumerate(U)]
if __name__=='__main__':
 with open('q4shift.txt','w')as f:
  for d in range(-4,4):
   T1=phases(d)
   print(d,[len(S)for S in T1[0]],[fixed(S)for S in T1[0]],all(not (x%32==16)for L in T1 for S in L for x in S))
   for t,Y in enumerate(T1[:4]):
    for v,S in enumerate(Y):
     for x in sorted(S):print(d,t,v,x,file=f)
