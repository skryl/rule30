exec(open('r30-head-confirm.py').read().split("if __name__")[0])
def command(wmax=7,T=150,anch=18):
 cands=[]; count=0
 masks={}
 for w in range(1,wmax+1):
  for i in range(anch,L-w+2):
   allowed=set(range(1<<w))-seen(safe[:20]+bad[:20],i,w)
   if not allowed:continue
   elt=[0]*(1<<w)
   for z in sorted(allowed):
    elt[z]=1<<count;count+=1
    cands.append((i,w,z))
   masks[i,w]=elt
 print(count,flush=True)
 A=(1<<count)-1
 reach={x:A for x in bad[20]}
 rec=0
 for t in range(20,T+1):
  carry=0
  fresh={}
  for x,v in reach.items():
   r=0
   for (i,w),m in masks.items():
    r|=m[x>>(i-1)&((1<<w)-1)]
   g=v&~r
   if not g:continue
   if t%10==0 and valid(x): rec|=g;continue
   carry|=g
   for y in succ(x,t):fresh[y]=fresh.get(y,0)|g
  if rec&~carry:
   wins=[c for n,c in enumerate(cands) if (rec&~carry)&(1<<n)]
   print(t,len(wins),wins[:10],flush=True);return
  reach=fresh
  if t%10==0:print(t,len(reach),carry.bit_count(),rec.bit_count(),flush=True)
  if len(reach)>200000:break
if __name__=='__main__':command(6,120)
