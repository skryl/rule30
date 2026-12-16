from collections import Counter,defaultdict
from glob import glob
def parse(l):
 vals=list(map(int,l.split()))
 j,A,B,q,r,s=vals[:6];f=(1<<j)-1;i=6
 out=[]
 for g in [0,1]:
  m=vals[i];i+=1;d=defaultdict(set)
  for k in range(m):
   a,b=vals[i],vals[i+1];i+=2;d[b&f].add(a&f)
  out.append(d)
 return j,A,B,(q,r,s),*out
def summary(path):
 t=Counter();cnt=0
 for l in open(path):
  j,A,B,q,d,e=parse(l);t[len(d),len(e),len(set(d)&set(e))]+=1
  if cnt<4:print(path,j,A,B,[(k,len(v))for k,v in d.items()],[(k,len(v))for k,v in e.items()])
  cnt+=1
 print(path,t.most_common(5))
if __name__=='__main__':
 for path in sorted(glob('ptqx*.log')):summary(path)
