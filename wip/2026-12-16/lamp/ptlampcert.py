from ptall2 import *
K=json.load(open('ptall2_4.json'))
C=[372171,86220,304917,183134,152766,131349]
def verify(iw=680,D=285):
 for j,(h,y) in enumerate(init8(iw)):
  g,z,p=adv(y,h,K+C)
  w,v,u=force(z,g,D)
  print(j,h,g,w,classes[j],max((first(v^x),i)for i,x in enumerate(X)),end='; ')
 print()
if __name__=='__main__':
 verify()
 for w in [665,675,680,690,700]:
  print(w,[(lambda r:(r[0],first(r[1]^x)))(force(x,w,20))for x in X])
  print('init',[(lambda r:(r[0],first(r[1]^X[mark(a,b)])))(force(init^(a<<221)^((1-b)<<231),710,225))for a in range(2)for b in range(2)])
