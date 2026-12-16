import sys
sys.path.insert(0,'../recurrent')
from bfs import advance
from itertools import product
def emit(q,w):return advance(q,tuple(map(int,w)))
def tx(q,w):return ''.join(map(str,emit(q,w)[1]))
def trim(q,w):
 while '33333'in w:w=w.replace('33333','')
 neutral=['012','2','','','0124'][q]
 w=w.lstrip(neutral).rstrip(neutral)
 return w
def seq(q,w,L=12):
 w=trim(q,w)
 for i in range(L):
  d=w.count('3')%5
  print(i,d,len(w),w[:45],w[-20:])
  if not w or len(w)>500000:break
  w=trim(q,tx(q,w*(5 if d else 1)))
if __name__=='__main__':
 for q in (0,4):
  for w in ('30','34','44','33413413402424013','34340401340101340','4'+'3'+'4'):
   print('q',q,w);seq(q,w)
