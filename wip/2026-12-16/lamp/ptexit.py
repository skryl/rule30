from ptverify import *
R=Q+[313547,231782,323610]
def adv(x,w,cmds):
 out=[]
 for q in cmds:
  y=x<<19|q;w,s=best(y,w+19);x=ev(y,13)&((1<<w)-1);out.append((w,s))
 return w,x,out
def advcut(X,w,q,flip):
 y=X<<19|q
 return ev(ev(y,10)^(flip<<227),3)
if __name__=='__main__':
 for b in range(2):
  h,z,ps=adv(STATES[b],228,R[:11])
  print(h,b,ps)
  x=advcut(z,h,R[11],0);print('light',ev(z<<19|R[11],10)>>227&1)
  for f in range(2):
   x=advcut(z,h,R[11],f)
   k,y,ps=adv(x,h-7,R[12:])
   print('final',k,y%(1<<20),ps[:5])
