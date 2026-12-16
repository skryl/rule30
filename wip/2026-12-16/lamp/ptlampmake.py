from ptlampnew import *
def records():
 m=dict(init=hex(init%2**710))
 for i,x in enumerate(X):
  m['wide'+str(i)]=hex(x%2**690)
  wi,zi,pp=force(init^((i//2)<<221)^((i%2)<<231),710,225)
  assert min(wi,first(zi^x))>=690
  m['load'+str(i)]=pp
  g,u,rr=adv(x,690,R)
  m['middle'+str(i)]=hex(u%2**690);m['first'+str(i)]=rr
  print('first',i,g)
  g,y,p=launch(x)
  m['pre'+str(i)]=p;m['hinge'+str(i)]=hex(y%2**687)
  print('width',i,g,ev(y<<19|W,8)>>22&1)
  assert g>=687
  for f in range(2):
   j=i+4*f
   g,z,p=adv(hinge(y,f),680,[W]*8+L)
   m['travel'+str(j)]=p;m['after'+str(j)]=hex(z%2**730)
   w,v,b=force(z,730,225)
   assert g>=730 and min(w,first(v^X[classes[j]]))>=690
   m['settle'+str(j)]=b
  h,y,p=force(x,690,19)
  m['port'+str(i)]=hex(y%2**h);m['portPlan'+str(i)]=p
  for f in range(2):
   w,v,b=force(y^(f<<517),h,81)
   assert min(w,first(v^X[i^f]))>=690
   m['restore'+str(i+4*f)]=b
 json.dump(m,open('lamp.json','w'))
if __name__=='__main__':records()
