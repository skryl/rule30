from cut import *
from collections import Counter
if __name__=='__main__':
 d=defaultdict(set);g=defaultdict(set)
 for a,b,x in pairs():d[a].add((b,x));g[canonical(a)].add(a)
 print(len(d),[(x,len(z),len(x))for x,z in g.items()][:35])
 print('duplicates',[(k,[(a,w[:20])for a,w in v])for k,v in d.items()if len(v)>1])
 for a,v in d.items():
  if len(a)==7:print(a,[(q,w)for q,w in v])
