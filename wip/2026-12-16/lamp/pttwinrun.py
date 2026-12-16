from pttwin import *
import json
def describe(ys,k):
 print('cross',k,[first(ys[i]^ys[j])for i,j in itertools.combinations(range(4),2)],[y%2**58 for y in ys])
def extend(seed):
 rng=random.Random(seed);D,qs,xs=walk(seed,200)
 if min(D)<7:return
 print('got',seed,len(qs),D)
 describe(xs,len(qs))
 while max(D)>11 and min(D)>6:
  opts=list(options(xs,60,cost=4,limit=10,rng=rng))
  if not opts:break
  q,D=min(opts,key=lambda x:sum(x[1]));xs=move(xs,q);qs.append(q)
  describe(xs,len(qs))
 return xs,qs
if __name__=='__main__':
 for seed in [1,2,3,4,5]:
  out=extend(seed)
  if not out:continue
  xs,qs=out
  json.dump(qs,open('pttwin%d.json'%seed,'w'))
  for iw in (640,720,840):
   print('width',seed,iw,[(z[0],z[1]%2**24)for z in (adv(x,iw,R+qs)for x in X)])
