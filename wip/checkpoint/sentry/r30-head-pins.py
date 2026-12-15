from watch_head_sentry import *
def simulate(x,start,changes,T):
 prev=True;out=[]
 for t in range(start,start+T):
  if t in changes:x^=1<<(changes[t]-1)
  if t%10==0 and x%8192 in STABLE:return -t,out
  if not 958>>(t%10)&1 and x&1:return t,out
  if t%20==0:
   ready=x%(1<<28)==CORE and (x>>28)&15 in VALID
   if ready and (not prev or active(x>>28)):out.append((t,'A' if active(x>>28) else 'R',hex(x>>28&255)))
   prev=ready
  x=tick(x,958>>(t%10)&1)
 return None,out
def run(v):
 x=CORE+((SPACER+((0x4602f3 if v else 0x460278)<<15))<<28)
 for t in range(24700):
  if (v,t) in ((0,22140),(1,17220),(1,24640)):
   print(v,t,hex(x%(1<<64)))
   for dt,j in [(0,42),(0,43),(13,29),(35,27),(25,27),(14,28),(19,26),(15,27),(34,28),(36,26),(39,26)]:
    ret,y=simulate(x,t,{t+dt:j},24000)
    print(dt,j,ret,y[:4])
  x=tick(x,958>>(t%10)&1)
if __name__=='__main__':run(1);run(0)
