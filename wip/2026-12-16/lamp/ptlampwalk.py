from ptlamps import *
import itertools
def walk1(seed,points=roles(),subset=(0,1,2,3),goal=36,bound=230,log=False):
 rng=random.Random(seed);ys=tuple(points[i]for i in subset);D=rd(ys);qs=[]
 for j in range(bound):
  got=None
  for c in (2,4,6,9,12,15,18,22,26):
   opts=list(options3(ys,max(D)//2+35,cost=c,limit=9,rng=rng))
   if opts:
    got=min(opts,key=lambda pair:(sum(max(goal-15,d)for d in pair[1]),pair[1][-1],rng.random()));break
  if not got:
   print('fail',j,D,flush=True);return
  q,new=got
  ys=move(ys,q);points=move(points,q);qs.append(q)
  if new[0]<9 or j%8==0 or max(new)<65:new=rd(ys,max(D)//2+35)
  D=new
  if log and not (j+1)%30:print(seed,j+1,D,flush=True)
  if max(D)<=goal and len(qs)%3==0:break
 return qs,points
if __name__=='__main__':
 for seed in range(1,4):
  qs,ys=walk1(seed)
  print('seed',seed,'n',len(qs))
  collect(ys)
