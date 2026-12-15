from drive import *
P=34
seen=explore(bits(U*2),P)
print(len(seen),flush=True)
def prefix(c):
 w=trits(c,P)
 x=seen[c]
 seq=[c]
 while x is not None:
  seq.append(x);x=seen[x]
 return sum((a&1)<<i for i,(a,b) in enumerate(seq[:-1])),len(seq)-1
def produce():
 for z in seen:
  A,Y=z
  if Y.bit_count()%2:continue
  for q,v in [(q0,q1),(q1,q0)]:
   x=q
   valid=True
   for j,u in enumerate(U*2):
    if O(x)!=int(u):
     valid=False;break
    x=T(x,(A>>j&1)+(Y>>j&1),26)
   if valid and x in (q,v):
    yield z,q,x,read(v,trits(z,P))[1]
if __name__=='__main__':
 for e in produce():
  z,q,x,y=e
  print('case',hex(q),hex(x),hex(y),trits(z,P),prefix(z),flush=True)
