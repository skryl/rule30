from monitor import *
import sys
from pathlib import Path
sys.path.append(str(Path(__file__).resolve().parents[3]))
from rule30 import Program
from compass_queue import launch,header
from compass_tally import Board,evolve
def case(rules):
 p=Program(tuple(rules));q=Board(0,header(p))
 for k in range(1,9):
  w=q.distance(k)
  emit=lambda wd:evolve(int(q.header[::-1],2)<<w,q.P*launch(0,wd)+1)
  bits=[emit(wd) for wd in ('','0','1')]
  if max(bits)>=1<<60:continue
  yield k,q.P,w,*bits
def arr(v):return '{'+','.join(map(str,v))+'}'
with open('mtbl.inc','w') as f:
 print(f'const int c[11]={arr(h.bit(46+39*t) for t in range(11))};',file=f)
 print(f'const unsigned long long pure[11]={arr(str(y(t)&((1<<64)-1))+"ull" for t in range(11))};',file=f)
 print('const int cold[11][512]={'+','.join(arr(int(i in r) for i in range(512)) for r in R)+'};',file=f)
 print('const int lft[11]='+arr(y(t)>>140 for t in range(11))+';',file=f)
 print('const int pp[]='+arr(V[p] for p in range(-3,63,13))+';',file=f)
 print('struct Pair { int prog,j,P,w; unsigned long long a,b,h; };',file=f)
 print('const Pair pairs[]={',file=f)
 for j,rules in enumerate([('1','1'),('1',''),('1','0'),('0','1'),('',),('1',)]):
  for v in case(rules):print(arr((j,*v))+',',file=f)
 print('};',file=f)
