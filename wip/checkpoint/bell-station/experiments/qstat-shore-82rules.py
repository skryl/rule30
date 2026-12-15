exec(open('qstat-shore-82class.py').read().rsplit('if __name__',1)[0]);
def conditions(p):
 R=[];pre=spread(W,n,26,-p-26);w=spread(W,n,14,-p-14)
 for x in range(1<<14):
  z=(x<<26)|pre
  for _ in range(13):z^=(z>>1)|(z>>2)
  q=(z^w)&((1<<14)-1)
  b=(15-(q&-q).bit_length())if q else 0
  R.append(b)
 P={}
 def dfs(a,t):
  k=R[a::1<<t]
  if len(set(k))==1:P[t,a]=k[0]
  else:dfs(a,t+1);dfs(a+(1<<t),t+1)
 dfs(0,0)
 print('phase',p,'walls',hex(pre),hex(w),'labels',len(P),Counter(R),Counter(P.values()))
 for k in sorted(set(P.values())):
  print('change',k,sorted([(t,hex(a))for (t,a),v in P.items()if v==k])[:24])
if __name__=='__main__':
 for p in [7,0,6,8,12]:conditions(p)
