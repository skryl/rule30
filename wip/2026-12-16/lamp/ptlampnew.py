from ptlamptime import *
L=K[:256]+[154626,171568,284580,416554,181897,378630,437607,444800,316774,139313,343836,369813,335392,453299,139410,162510,308274,363618,279022]
XW=690;IW=710
def launch(x):
 return adv(x,XW,R+[W]*6)
def hinge(s,f):
 return ev(ev(s<<19|W,8)^(f<<22),5)
def audit(h0=0):
 vals=[]
 for j in range(8):
  h,y,r=launch(X[j%4])
  g,z,p=adv(hinge(y,j//4),h0 or h-7,[W]*8+L)
  t,v,a=force(z,g,265)
  print(j,h,g,t,first(v^X[classes[j]]),end=';')
  vals.append(min(t,first(v^X[classes[j]])))
 print('min',min(vals))
if __name__=='__main__':
 for h in [0,640,650,660,670,680,685,690]:audit(h)
