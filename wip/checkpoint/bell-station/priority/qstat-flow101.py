exec(open('qstat-pair101.py').read().split('if __name__==')[0])
def candidates():
 hit=[]; erases={}
 active = [p for p in possible(stop=120)]
 for t,p,k in active:
  if k!='OR':continue
  e=[row[t]^(1<<(off+p)) for row in rows];j=t
  for u,q,w in active:
   if u<=t or u-t>40 or w!='XOR':continue
   if q>p or q<p-2*(u-t):continue
   for _ in range(u-j):e=[G(x)for x in e]
   j=u
   if any((e[i]>>(off+q))&1!=b for i,b in enumerate([1,0,0,1])):continue
   if (u,q) not in erases:
    erases[u,q]=[fate(row[u]^(1<<(off+q)),u)for row in rows]
   R=erases[u,q]
   a=[fate(row[t]^(1<<(off+p)),t)for row in rows]
   if all(v[0]=='R' for v in R):
    print(t,p+t,u,q+u,R,a,flush=True)
if __name__=='__main__':candidates()
