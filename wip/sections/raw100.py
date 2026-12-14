from rawpair import *
def allvalid():
 found=[]
 for line in open('rawpairs'):
  if len(line.split())!=9:continue
  w,q,a,x,t,z,y,u,v=map(int,line.split())
  if min(z,v)%10!=0:continue
  i,j=run(q,a<<(170-w),0,70),run(q,a<<(170-w),1,70)
  if i and j and i[0]!=j[0]:
   found.append((max(i[1],j[1]),q,w,a,i,j))
 return found
def scan():
 found=allvalid()
 print(len(found))
 for n,q,w,a,i,j in found:
  ops={}
  for k in range(1,w+1):
   z=a^(1<<(w-k));r,s=run(q,z<<(170-w),0,70),run(q,z<<(170-w),1,70)
   if r and s: ops[k]=(r[0],s[0])
  print(q,w,a,(i[0],j[0]),ops)
if __name__=='__main__':scan()
