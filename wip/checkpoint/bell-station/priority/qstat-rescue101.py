exec(open('qstat-pair101.py').read().split('if __name__==')[0])
def look():
 for line in open('qstat-flow101.txt'):
  if line[0]=='{' or line.count("'R'")<8:continue
  t,p,u,q=map(int,line.split()[:4]);p-=t;q-=u
  r=[]
  for idx,row in enumerate(rows):
   x=row[t]^(1<<(off+p))
   for _ in range(u-t):x=G(x)
   x ^= 1<<(off+q)
   r.append(fate(x,u))
  print(t,p+t,u,q+u,r)
look()
