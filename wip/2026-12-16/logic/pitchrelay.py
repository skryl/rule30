from pitchdouble import *
G=(0,4,2,3)
I=(4,2,0,1)
J=(0,2,4,3)
PGATE=(152106,473004,153202,153035,421434,153202,152899,494063,153202,154672,126345,153202,154431,219270,153202)
PLIVE=(152939,448445,153202,152943,27464,153202,152899,358672,153202,154628,168368,153202,154431,219270,153202)
PQUIET=(152943,27464,153202,152950,382448,153202,152896,425083,153202,154431,219270,153202,152899,358672,153202)
PQUIET_FLIP=(152943,27464,153202,152920,139966,153202,152899,219270,153202,154431,219270,153202,152899,358672,153202)
PLEAVE=(152939,448445,153202,153035,421434,153202,152899,494063,153202,154683,41298,153202,152899,358672,153202)
PLEAVE_FLIP=(152950,382448,153202,152898,179793,153202,152899,494063,153202,154683,41298,153202,152899,358672,153202)
FAMILIES=(PGATE,PLIVE,PQUIET,PQUIET_FLIP,PLEAVE,PLEAVE_FLIP)
def initial(i):return (G,I,G,G,I,I)[i]
def final(i):return (I,I,G,J,G,J)[i]
def register(kind,u,j,i):
 g=FAMILIES[kind]
 z,w,h=go(norm(initial(kind)[u]),g[:j])
 x=(z<<19)|g[j]
 n,p=paths(x,w+19,i)
 return evo(x,i)&((1<<n)-1),n,p,x,w,h
def edit(kind,u,j,i,flip=True):
 y,n,p,x,w,h=register(kind,u,j,i)
 g=FAMILIES[kind]
 if flip:y^=1<<(31-i)
 t=13-i
 r,s=paths(y,n,t)
 v,k,f=go(evo(y,t)&((1<<r)-1),g[j+1:],r)
 return val(v&1048575),k,r,s,n,p,x,w,h,f
def check():
 for kind,g in enumerate(FAMILIES):
  print('kind',kind)
  for u in range(4):
   profile=[]
   z=norm(initial(kind)[u])
   y,w,p=go(z,g)
   assert y&1048575==norm(final(kind)[u]) and w>=20
   for j in range(5):
    q,n,*_=register(kind,u,j*3+1,4); a=q>>27&1
    if j in (2,4):
     q,n,*_=register(kind,u,j*3+1,12);b=q>>19&1
     assert n>=20
    else:b=None
    profile.append((a,b))
   print(u,profile)
   if kind==0:
    for f in (0,1):
      v,k,r,s,n,a,*_=edit(kind,u,1,4,f);print('gate',f,v,k,r,s,n,a)
   if kind<2:
    v,k,r,s,n,a,*_=edit(kind,u,13,12);print('lamp',v,k,r,s,n,a)
def first_test():
 states=[]
 for u in range(4):
   y,n,*_=register(0,u,1,4)
   states.append(y)
 for w in range(31,37):
  for high in range(1<<max(0,w-31)):
   ok=True
   for u in range(4):
    y=(states[u]&((1<<31)-1))+(high<<31)
    z=paths(y,w,9)[0]
    m,k,p=go(evo(y,9)&((1<<z)-1),PGATE[2:],z)
    if k<20 or m&1048575!=norm(I[u]):ok=False
   if ok:print('direct',w,high)
if __name__=='__main__':check();first_test()
