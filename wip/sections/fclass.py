from fcolumns import *
import functools
truth=functools.cache(truth)
def bits(x,n):return format(x,f'0{n}b')[::-1]
def pval(u,L=14,D=8):
 f=[run(u|(i<<L),D)&1 for i in range(1<<(2*D-L+1))]
 return ''.join(map(str,f))
if __name__=='__main__':
 for t in [84,168,85]:
  p=[u for u in range(16384) if truth(u)==t]
  print(len(p),' '.join(map(lambda u:bits(u,14),p[:40])))
  m=(1<<14)-1
  for a in p:m&=~(a^p[0])
  print(bits(m,14),bits(p[0]&m,14))
  print('common final')
  for i in range(1,15):
   if len(set(u>>(14-i) for u in p))==1:print(i,bits(p[0]>>(14-i),i))
