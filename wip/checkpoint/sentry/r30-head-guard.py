exec(open('r30-head-confirm.py').read().split("if __name__")[0])
profiles=[next(iter(s)) for s in safe[:20]]
def analyze(M,T=230):
 p=bad[20]; dates=set();pmax=0
 for t in range(20,T):
  mask=(1<<M)-1; old=profiles[t%20]% (mask+1)
  if any(x&mask!=old for x in p):dates.add(t%20)
  p={y for x in p if x&mask==old for y in succ(x,t)}
  pmax=max(pmax,len(p))
  if len(p)>40000:break
 print(M,'marker', ''.join(str(1 & (x>>(M-1))) for x in profiles),sorted(dates),len(p),pmax,t,flush=True)
 for w in range(1,9):
  pattern=lambda x:x>>(M-w)&((1<<w)-1)
  regs=set(pattern(x) for x in profiles)
  keys=set(pattern(profiles[t])^(1<<(w-1)) for t in dates)
  if len(keys)==1 and not keys.intersection(regs):print('GOOD',M,w,keys);break
if __name__=='__main__':
 for M in range(28,12,-1):analyze(M)
