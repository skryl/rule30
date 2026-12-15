exec(open('qstat-pair101.py').read().split('if __name__==')[0])
for t,j in [(28,38),(29,33),(30,40),(34,34),(36,35)]:
 print(t,j)
 for row in rows:
  i=off+j-t
  x=row[t]^(1<<i)
  z,u=fate(x,t)
  for k in range(u-t):x=G(x)
  d=x^BG[u]; p=(d&-d).bit_length()-1-off-3
  print(' ',(row[t]>>i)&1,z,u,p,p+u,p+2*u+5)
