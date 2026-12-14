from itertools import combinations
A={int(a[1:],16):int(b[-1]) for line in open('rawthree.out') if line.startswith('n') for a,b in [line.split()]}
for v in range(8):
 print(v,[hex(x) for x in A if A[x]==v][:5])
pairs=[]
for x,v in A.items():
 for i in range(5,30):
  z=x^(1<<i)
  if z in A and v<A[z]:pairs.append((v,A[z],max(x,z).bit_length(),x,z,i))
print('pairs',len(pairs),sorted(set((a,b) for a,b,*_ in pairs)))
for v,w in sorted(set((a,b) for a,b,*_ in pairs)):
 _,_,k,x,z,i=min(t for t in pairs if t[0]==v and t[1]==w)
 print(v,w,k,hex(x),hex(z),i)
for k in [2,3]:
 sets=[]
 for x in A:
  pos=[i for i in range(5,30) if (x>>i)&1==0 and (x^(1<<i)) in A]
  for sites in combinations(pos,k):
   deltas=[A.get(x^sum(1<<sites[j] for j in range(k) if i>>j&1)) for i in range(1<<k)]
   if None in deltas:continue
   if len(set(deltas))>=3:sets.append((-len(set(deltas)),max(sites[-1],x.bit_length()),x,sites,deltas))
 print('cubes',k,len(sets),sorted(sets)[:12])
