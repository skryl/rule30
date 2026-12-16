from ptmulti import *
import functools
def testearly(q,a,b,d,e):
 for t in range(13):
  for j in range(26-2*t,31-2*t):
   if j<0:continue
   outputs=[]
   for z in [a,b]:
    v=(z<<19)|q[0]
    w,_=best(v,31,t);v=ev(v,t)
    if j>=w:break
    o=(v>>j)&1
    v^=1<<j
    w,_=best(v,w,13-t);v=ev(v,13-t)
    for p in q[1:]:
     y=(v<<19)|p
     w,_=best(y,w+19,13);v=ev(y,13)
    x=v%4096
    if w<12 or x not in (d,e):break
    outputs.append((o,int(x==d),w))
   if len(outputs)!=2 or outputs[0][0]!=outputs[1][0]:continue
   if outputs[0][1]==1 and outputs[1][1]==0:continue
   yield t,j-19+t,outputs
def closure():
 for fname in ['ptc3.log','ptc3b.log']:
  for l in open(fname):
   z,a,b,d,e,q,r,s=map(int,l.split());yield ((q,r,s),a,b,d,e)
if __name__=='__main__':
 for z in rec[:6]+list(closure()):
  seq=list(testearly(*z));print(z[0],len(seq),[q for q in seq if q[-1][0][1]==0 and q[-1][1][1]==1],seq[:2])

