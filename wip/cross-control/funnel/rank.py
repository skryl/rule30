exec(open('funnel/ref.py').read().split("if __name__")[0])
import sys
def pos(x):return [i+1 for i in range(x.bit_length())if x>>i&1]
for st in open(sys.argv[1]):
 _,level,score,w,p,a,b=st.split()
 w,p,a,b=map(int,[w,p,a,b])
 z=[-1,-1,-1]
 r=[0]*4
 for P,A,B in product(range(2),repeat=3):
  x=w^p*P^a*A^b*B
  y=openGate(x)
  v=store(y)
  assert v&1==(B if P else A)
  for k,b0 in enumerate([P,A,B]):z[k]&=v if b0 else ~v
  for Q in (0,1):
   q=resume(v,Q)
   u=store(q)
   assert u&1==(B if Q else A)
   uu=store(resume(u))
   if uu&1==(B if u&1 else A):r[0 if Q==v&1 else 1]+=1
   vy=y^(4 if P else 2)
   z2=resume(store(vy),Q)
   if store(z2)&1==(B if Q else A):r[2 if Q!=v&1 else 3]+=1
 print(score,w,p,a,b,'fields',*[pos(k&~w) for k in [p,a,b]],'high',*[pos(k)for k in z],'ext',r)
