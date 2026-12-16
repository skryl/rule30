from station import *
for st,path in [(749,[(8608,8609),(8599,8605),(8516,8595),(8553,8644)]),(460,[(5753,5754),(5719,5875),(5736,5767),(5743,5744)]),(167,[(4183,4227),(4199,4236),(4081,4159),(4108,4164)])]:
 print(st)
 for i,(x,y) in enumerate(path):
  u=stage(i);C=cursor(i)
  v=stage((i+1)%4);p=PHASES[i];q=PHASES[(i+1)%4]
  x1=path[(i+1)%4][0]
  for s in range(3):
   d=s*st*5;t=(p+y)%5
   tag=[(C[y-d]+d+j,(q+C[y-d]+d+j)%5)for j,b in enumerate(TABLE[t])if b=='1']
   print(i,s,x,y,'h',u[x-d],u[y-d],t,'px',C[x-d]+d,(C[x-d]+d)%5,'py',C[y-d]+d,(C[y-d]+d)%5,'tag',tag,'next',v[x1-d],v[x1-d-1:x1-d+3])
