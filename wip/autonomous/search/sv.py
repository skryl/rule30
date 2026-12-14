from qhidden import *
from watch_duet import WORDS,segments
from watch_vault import ZERO
from watch_ray import LOADER,execute
from random import Random
r=Random(1)
PRE=(74,ZERO),(70,0x3f911050fc80073757),(74,0x2fb2efad0fc80073757),(68,0x9621050fc80073757),(60,0xb4890fc80073757),(70,0x123cd490fc80073757)
POST=(72,0xf5e9366eb3397c353f),(75,0x534c28d779b397c353f),(66,0x100e3beb3397c353f),(75,0x5f58ba0779b397c353f)
def checkcode(x):
 for i,(m,y) in enumerate(PRE+POST):
  if x%(1<<m)==y:return i
 return -1
def randoms(bit,num,mode):
 if mode=='raw':return [execute(LOADER,(r.getrandbits(300)<<1)|bit)for _ in range(num)]
 if mode=='pair':return [WORDS[3-2*bit]|(r.getrandbits(300)<<42)for _ in range(num)]
 return [WORDS[mode]|(r.getrandbits(300)<<42)for _ in range(num)]
def stats(X):
 diff=0
 for x in X:diff|=x^X[0]
 return ((diff&-diff).bit_length()-1,sorted(Counter(tag(x)for x in X).items(),key=str),sorted(Counter(checkcode(x) for x in X).items()))
if __name__=='__main__':
 for m in ('raw','pair'):
  for b in range(2):
   X=randoms(b,80,m)
   for i in range(16):
    print(m,b,i,*stats(X))
    X=[preload(x,1)for x in X]
