from q15lag import *
def read(file,n):
 return next(int(p[2],0)for p in map(str.split,open(file))if p[:2]==['word',str(n)])
if __name__=='__main__':
 import sys,collections
 x=read(sys.argv[1],int(sys.argv[2]));n=sim(x,120)
 print('origin',n,x.bit_length(),flush=True)
 J=collections.defaultdict(list)
 for j in range(16,35*n+144):
  if (x>>j)&1:continue
  k=sim(x|(1<<j),n)
  if k<n:J[k].append(j+1)
 for k in range(n):print(k,len(J[k]),J[k][-6:])
