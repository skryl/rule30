from pteast import *
from drum_east import STATES
def forms(path='ptrearm.log'):
 for l in open(path):
  v,W,k,*cmd=map(int,l.split())
  if v==1:yield cmd
def target(q,edits=(None,0,1,100,200,300,390,392,393,"early"),debug=True):
 words=Q+list(q)
 w=strip(tuple(words));origin=-len(w)-12
 for i,z in enumerate(STATES):
  row=Row(w+format(z,"0524b")[::-1],origin)
  wins=[(153,140,1),(546,-253,1),(585,-282,20)]
  answers=[]
  for k in edits:
   f=None if k==None else (0,209)if k=="early"else (153+k,140-k)
   name,(a,b,p)=sample(row,wins,flip=f)
   answers.append((int(a),int(b),int(p[::-1],2)))
  if debug:print(i,answers)
  yield i,answers
if __name__=='__main__':
 print('desired',1097+(238<<12),1097+(238<<12)+2048)
 for c in forms():
  print(c);list(target(c))

