from stable import *
def canon(p):return min(p[i:]+p[:i]for i in range(len(p)))

def allps():
 R=set()
 for name in sorted(glob.glob('del??.log')+glob.glob('d11-*.log')):
  for j,k,d,p,w in states(name):
   if d>1:continue
   t=block(j,p,w);u,c=cuts(*t)
   R.update(canon(P)for i,P,x in c)
 for k in [4,6,7]:
  for s in open(f'/tmp/dec15-loom/recurrent/lp{k}'):
   if s.startswith('path '):R.add(canon(s.split()[1]))
 return sorted(R,key=lambda x:(len(x),x))
if __name__=='__main__':
 for p in allps():print(p)
