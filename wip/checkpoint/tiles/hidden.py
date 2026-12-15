from checkrelay import *
n=26;q0,q1=0x1ca53f4,0x2ca53f4
U='02020202021221212';W='1'+U[1:]
def read(x,z):
 out=''
 for a in z:
  out+=str(O(x));x=T(x,int(a),n)
 return out,x
if __name__=='__main__':
 for q in q0,q1:
  a,b=q,q
  print('q',q)
  for t,u in enumerate(U):
   for v in '12' if u in '12' else '':
    if u==v:continue
    r=U[:t]+v+U[t+1:]
    if '10' in r+r or '11' in r+r:continue
    out,z=read(q,r+4*U)
    delta=next((t for t,(x,y) in enumerate(zip(out,U*5)) if x!=y),None)
    print(t,u,v,a>>25,delta,hex(z),r)
   a=T(a,int(u),n)
