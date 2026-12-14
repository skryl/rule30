from rawpair import *
def scan():
 found=[]
 for line in open('rawpairs'):
  if len(line.split())!=9: continue
  w,q,a,x,t,z,y,u,v=map(int,line.split())
  if min(z,v)%2==0:continue
  i,j=run(q,a<<(2*70+30-w),0,70),run(q,a<<(2*70+30-w),1,70)
  if i and j and i[0]!=j[0]:
   found.append((max(i[1],j[1]),q,w,a,i,j))
 print(len(found));print(*sorted(found)[:20],sep='\n')
if __name__=='__main__':scan()
