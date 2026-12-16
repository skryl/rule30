from station import *
for A,B,path in [(-1094,-361,[(668,800),(689,730),(656,672),(628,635)]),(-361,948,[(5803,5819),(5789,5796),(5731,5863),(5738,5779)])]:
 print(A,B)
 for i,(x,y) in enumerate(path):
  u=stage(i);C=cursor(i)
  v=stage((i+1)%4);p=PHASES[i];q=PHASES[(i+1)%4];x1=path[(i+1)%4][0]
  for s in (0,A,B,A+B):
   d=s*5;t=(p+y)%5
   tag=[(C[y-d]+d+j,(q+C[y-d]+d+j)%5)for j,b in enumerate(TABLE[t])if b=='1']
   print(i,s,x,y,'h',u[x-d],u[y-d],t,'px',C[x-d]+d,(C[x-d]+d)%5,'py',C[y-d]+d,(C[y-d]+d)%5,'tag',tag,'next',v[x1-d],v[x1-d-1:x1-d+3])
