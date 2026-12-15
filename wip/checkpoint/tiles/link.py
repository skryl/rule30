from carriers import *
fp=open('rings.out').readlines()
def show(k,t=1):
 root=fp[k].split()[3]
 p=len(root)*t
 vis=explore(bits(root*t),p)
 print(k,'p=',p,'reach',len(vis))
 for i,v in enumerate(fp):
  w=v.split()[3]
  if p%len(w):continue
  a=w*(p//len(w))
  opts=[]
  for j in range(len(w)):
   z=bits(a[j:]+a[:j])
   if z in vis:
    data=''
    while vis[z]!=None:
     data+=str(z[0]&1);z=vis[z]
    opts.append((len(data),j,data[:10]))
  if opts:print(i,len(w),len(opts),min(opts))
for k in [19,20,21,23,24,25,26,9,16]:show(k)
