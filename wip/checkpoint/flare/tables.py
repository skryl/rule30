from route import *
from open import Open
def line(name,rows):
 print(f'def {name} : Nat → Nat')
 for i,n in enumerate(rows):print(f'  | {i} => {hex(n)}')
 print('  | _ => 0\n')
def mask(S):return sum(1<<x for x in S)
def traces():
 c=hot(5)
 m=dict(c.branches())
 line('flight',[mask(m[(j+1)%26]) for j in range(26)])
 h={176,432}
 while True:
  q=h
  for t in range(11):q=run(c,18,t,0,q,9,False)
  if len(q|h)==len(h):break
  h=h|q
 A=[]
 for t in range(11):
  A.append(mask(h));h=run(c,18,t,0,h,9,False)
 line('shield',A)
 r=route(5)
 line('spark',[mask(q) for a,q in r])
 line('draw',[5-a for a,q in r])
 o=Open(8,4)
 q={8};s=[]
 for t in range(12):
  s.append(mask(q));q={y for x in q for y in o.go((t+1)%11,x)}
 line('standby',s)
if __name__=='__main__':traces()
