from phcheck import *
def loadgen(path):
 return [tuple(map(int,line.split()))for line in open(path)if line.strip()]
def edges(s):
 return loadgen("ph-%d-%d-0.log"%(s,(s+1)%5))
def paths(start,seq):
 v={start:[]}
 for E in seq:
  v={e[9:11]:v[e[4:6]]+[e] for e in E if e[4:6]in v}
 return v
hold=[edges(s)for s in (2,0,3,1,4)]
launch=[e for e in edges(4)if e[4:6]==(1426,626)and all(q[0]for q in both(" ".join(map(str,e))))]
def release2():
 return loadgen("ph-release2.log")
def consume():
 return loadgen("ph-eat.log")
def chain():
 first=launch[0]
 mid=first[9:11]
 closed=paths(mid,hold).get(mid)
 if closed:print('closed',closed)
 v=paths(mid,hold+[release2(),consume()])
 print(v.get((626,1426)))
if __name__=='__main__':
 print('launch',launch);chain()

