from ptloop import *
def inspect(k,total=30,wait=225,commands=S):
 y=[adv(x,640,R+commands[:k])[1]for x in X]
 m=Counter()
 for j,(qs,zs) in enumerate(endings(y,count=total*9)):
  v=[settle(z,wait)for z in zs]
  key=tuple(tag(z,640)for z in v)
  m[key]+=1
  if min(key)>=0 and len(set(key))==4 and m[key]==1:
   print('success',k,j,key,qs,flush=True)
   if key==(3,1,2,0):return m
  if j>=total:break
 print(k,'types',len(m),'tops',m.most_common(3),flush=True)
 return m
if __name__=='__main__':
 for seed in [1,3,5]:
  K=json.load(open('pttwin%d.json'%seed));print('seed',seed)
  for k in [90,96,102,108,114,120,126]:inspect(k,50,225,K)
