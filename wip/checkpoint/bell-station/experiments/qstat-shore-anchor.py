exec(open('qstat-shore-walk.py').read().rsplit('if __name__',1)[0])
from collections import Counter
from itertools import product

def graph(k,t):
 self=Model(k);a=frozenset(range(1<<k));states=[(a,h&1,h>>1)for h in range(4)];id={e:i for i,e in enumerate(states)}
 C=[];B=[];d=[0]*4
 for i,s in enumerate(states):
  if d[i]>=t:break
  c,b=self.next(*s)
  for z in c:
   if z not in id:id[z]=len(states);states.append(z);d.append(d[i]+1)
  C.append([id[z]for z in c]);B.append(b)
 print('k',k,'t',t,'states',len(states),len(C),flush=True)
 return states,C,B

def walk(T,k):
 V,C,B=graph(k,T);score=[-100]*len(V);score[:4]=[0]*4
 N=[]
 for _ in range(T):
  N.append(score)
  score=[max(x,B[i]-1+max(score[j]for j in C[i])) if i<len(B)else x for i,x in enumerate(score)]
 print('best',score[:4]);results=[]
 def dfs(i,h,s,a):
  if a and i<4 and i==h:
   if s>=0:results.append(a)
  if len(a)==T or N[T-len(a)-1][i]+s+10<0:return
  b=B[i];s=s+b-1
  for j in C[i]:
   if N[T-len(a)-1][j]+s<0:continue
   if j<4 and j<h:continue
   dfs(j,h,s,a+[(V[i][1]+2*V[i][2],b)])
 for i in range(4):dfs(i,i,0,[])
 print('closed',len(results),Counter(len(a)for a in results),flush=True)
 for a in results:
  r=left(a,k,False)
  if r is not None and sum(b for h,b in a)==len(a):
   print('found',len(a),sum(b-1 for h,b in a),r, ''.join(str(h)+str(b)for h,b in a),flush=True)
if __name__=='__main__':walk(int(sys.argv[1]),int(sys.argv[2]))
