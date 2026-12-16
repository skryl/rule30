from phcycle import *
def bothpass(e):return all(q[0]for q in both(" ".join(map(str,e))))
def setup(j):
 a,b,c,d,e=[loadgen("pt%d-%d-%d.log"%(j,p,(p+3)%5))for p in (0,3,1,4,2)]
 oo=loadgen("pt%d-open.log"%j)
 ee=[i for i in d if bothpass(i)]
 ot=[i for i in oo if i[4]==i[5]+(1<<j)]
 print("counts",len(oo),len(ot),len(ee))
 for i in ee:
  src,dst=i[4:6],i[9:11]
  cycle=paths(dst,[e,a,b,c]).get(src)
  if not cycle:continue
  L,U,V,W=cycle
  os=[x for x in ot if x[9:11]==L[9:11]]
  print("pot",src,dst,len(os))
  if os:
   return os,[L,U,V,W,i]
if __name__=="__main__":print(setup(3))
