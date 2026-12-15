exec(open('qstat-shore-82class.py').read().rsplit('if __name__',1)[0]);
def mode(p,w,x):
 pre=spread(W,n,12,-p-12);R=[];M=(1<<w)-1
 for z in range(1<<14):
  s=((x|(z<<w))<<12)|pre
  for _ in range(13):s^=(s>>1)|(s>>2)
  R.append(s&M)
 D=[]
 def dfs(a,t):
  k=R[a::1<<t]
  if len(set(k))==1:D.append((t,a,k[0]));return
  dfs(a,t+1);dfs(a+(1<<t),t+1)
 dfs(0,0)
 print('post',w,hex(x),'classes',len(D),Counter(hex(i) for i in R).most_common(6))
 for i in sorted(set(R)):
  if i!=x:print('miss',hex(i),[(t,hex(a))for t,a,q in D if q==i][:16])
if __name__=='__main__':
 for w,x in [(4,10),(5,10),(5,26),(6,10),(6,26),(6,42),(6,58)]:mode(7,w,x)
