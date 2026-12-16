from ptwheel2 import *
def build():
 m=dict(C=C)
 for i,x in enumerate(X):
  h,y,_=adv(x,640,R);z=y%(1<<640)
  h,g,u=adv(z,640,K+C)
  k=min(h,640)
  print('after route',i,h)
  w,p,v=force(g,k,225)
  print('end',w,first(p^X[[3,1,2,0][i]]))
  m['ride'+str(i)]=u
  m['stop'+str(i)]=hex(g%2**k)
  m['settle'+str(i)]=v
  h,s,o=force(x,640,19)
  print('port',h,s>>517&1)
  m['take'+str(i)]=o
  m['port'+str(i)]=hex(s%2**h)
  for f in range(2):
   w,p,v=force(s^(f<<517),h,101)
   print('restore',f,w,first(p^X[i^f]))
   m['recover'+str(i)+str(f)]=v
 json.dump(m,open('roll.json','w'))
if __name__=='__main__':build()
