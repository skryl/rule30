exec(open('qstat-bbell-guardwall.py').read().rsplit('if __name__',1)[0])
n,x,Y=ring(5,3)
def read(r):return x>>(r%n)&1
def word(r,w):return sum(read(r+i)<<i for i in range(w))
def choices():
 labels=[0,10,1,4,3]
 want=[7,7,5,3,1]
 C=[]
 for step in range(20,260,20):
  for j in range(n):
   if (j+1)%52 not in (0,19):continue
   if word(j,3)!=1:continue
   hits=[word(j+106*step*(l-3),3) for l in labels]
   C.append((sum(a!=b for a,b in zip(hits,want)),j,step,hits))
 return sorted(C)
def slots(step=160):
 for j in range(n):
  if (j+1)%52 not in (0,19):continue
  if word(j,3)!=1:continue
  D=[word(j+106*step*s,3)for s in range(13)]
  print(j,step,D)
if __name__=='__main__':
 print('best',choices()[:12])
 slots()
