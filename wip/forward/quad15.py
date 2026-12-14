from kit15 import *
from adder15 import un
def actual(w):
 z=[]
 for q in [0,1,4,2]:
  t,h,_=val(w,C[q])
  if t!='020' or len(h)!=1 or not h.issubset(C[1:]):return
  z.append([3,4,1,2].index(C.index(next(iter(h)))))
 return tuple(z)
def classes(nums):
 d={tuple(range(4))};A=nums
 for k in range(1,80):
  b={tuple(g[j]for j in a)for a in d for g in A}
  if len(b)==256:return k
  if len(b)==len(d)and set(b)==d:return len(b)/1000
  d=b
def find():
 seen=set();hits=[]
 for l in open('space15.30'):
  a,b,j,w=l.split();a,b,j=tuple(un(int(a))),tuple(un(int(b))),int(j)
  if min(len(set(a)),len(set(b)))<4 or len(group((a,b)))<24:continue
  v=w[:j]+'1'+w[j+1:]
  for i in range(30):
   if i==j:continue
   x=str(1-int(w[i]));z=w[:i]+x+w[i+1:];u=v[:i]+x+v[i+1:]
   if z==v or z in seen:continue
   c=actual(z)
   if not c:continue
   d=actual(u)
   if not d:continue
   if len(set(c))!=3 and len(set(d))!=3:continue
   m=classes((a,b,c,d))
   print(m,j,i,w,a,b,c,d,flush=True)
   hits.append((m,j,i,w,a,b,c,d))
   seen.update([w,v,z,u])
 return hits
if __name__=='__main__':find()
