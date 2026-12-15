import watch_head_siren as tw
from orbits import sample
from watch_program import STABLE
from compass_queue import Board
B=0xabf1de4
def trial(n,u,gate,T=3136):
 for v in (1,0):
  m=tw.setup(str(v),4,tw.spacer(B+(u<<28),28+n),Board(0,"11"))
  print('row',m)
  Y=29+n+T
  for flip in [None,(T,Y),(gate+13,29)]:
   R=[(t,0,37) for t in range(50000)]
   R.insert(T+1,(T,Y,12))
   mode,x=sample(m.row,R,flip=flip)
   msg=x.pop(T+1)
   first=next((t for t,row in enumerate(x) if row[:2]=="01"),None)
   stable=next((t for t in range(0,len(x),10) if int(x[t][1:14][::-1],2) in STABLE),None)
   flag=next((t for t,row in enumerate(x) if row[25:29]=='0110'),None)
   print(mode,flip,msg,x[gate][29:37],x[gate+13][25:33],flag,first,stable)
if __name__=='__main__':
 import sys
 trial(int(sys.argv[1]),int(sys.argv[2],16),int(sys.argv[3]))
