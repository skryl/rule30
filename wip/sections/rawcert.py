from motion101 import *
def cert(m,b,t,j):
 y=S(44,1,b).patch(18,m).patch(-j-18,0)
 w=y.w;v=0
 for u in range(t):
  assert y.w&3==ground(y.ph,2),(u,y.w&3,ground(y.ph,2))
  v|=(y.w&3)<<(2*u);y=y.next()
 assert y.w&31==17 and y.n>=5
 print('dispatchCutCertificate',f'cond{m}_{b}',w,v,0,1,0,1-j,t,80,t,0,1,0,60,16,'--',y.n)
for m in [38625,75489,78481,78689]:
 for b in [0,1]:
  t,j=((37,-58) if b^(m in [75489,78481]) else (26,-38))
  cert(m,b,t,j)
