from ptlampcert import *
import struct,subprocess
def solve(iw=690,k=249,extra=[],n=6,seed=42524,runs=1500000,goal=(170,195)):
 y=init8(iw)
 Y=[]
 for h,z in y:
  H,Z,_=adv(z,h,K[:k]+extra)
  if H<150:return []
  Y.append(Z)
 raw=b''.join(struct.pack('<Q',x>>(64*i)&((1<<64)-1))for i in range(14)for x in Y)
 p=subprocess.run(['./ptlong8',str(n),str(runs),str(seed),str(goal[0]),str(goal[1])],input=raw,capture_output=True)
 print("stats",k,iw,p.stderr.decode().strip(),flush=True)
 return [list(map(int,l.split()))[3:]for l in p.stdout.decode().splitlines()]
def works(qs,iw=690,k=249,n=225):
 out=[]
 for j,(h,y) in enumerate(init8(iw)):
  g,z,p=adv(y,h,K[:k]+qs)
  w,v,u=force(z,g,n)
  out.append(min(w,first(v^X[classes[j]])))
 return out
def probe():
 for k in [249,261]:
  extra=[]if k==249 else [W]*8
  for qs in solve(k=k,extra=extra):
   good=works(extra+qs,k=k)
   print("found",k,extra+qs,good,flush=True)
   if min(good)>=690:break
if __name__=='__main__':probe()
