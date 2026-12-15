exec(open('qstat-shore-graph.py').read().replace("exec(open('qstat-shore-walk.py').read().rsplit('if __name__',1)[0])",open('qstat-shore-walk.py').read().rsplit('if __name__',1)[0]).rsplit('if __name__',1)[0].replace('if c!=b:', 'if c<b:').replace('for j in range(c):','for j in range(b):').replace('p=V>>(c-j-1)','p=V>>(b-j-1)').replace('a=C[0][0]','a=C[0][0] if c==b else frozenset(range(1<<k))'))
def drop(T,k):
 V,C,B=graph(k,T);score=[0]*len(V)
 N=[]
 for _ in range(T):
  N.append(score)
  score=[B[i]-1+max(score[j]for j in C[i]) if i<len(B)else 0 for i in range(len(V))]
 print('best',score[:4]);results=[]
 def dfs(i,h,s,a):
  if len(a)==T-1:
   b=1-s
   if 0<=b<=B[i]:results.append(a+[(V[i][1]+2*V[i][2],b)])
   return
  b=B[i];s+=b-1
  for j in C[i]:
   if N[T-len(a)-1][j]+s<0:continue
   dfs(j,h,s,a+[(V[i][1]+2*V[i][2],b)])
 for i in range(4):dfs(i,i,0,[])
 print('paths',len(results),flush=True)
 for a in results:
  r=left(a,k,False)
  if r is not None:
   print('found',len(a),sum(b-1 for h,b in a),r, ''.join(str(h)+str(b)for h,b in a),flush=True)
if __name__=='__main__':drop(int(sys.argv[1]),int(sys.argv[2]))
