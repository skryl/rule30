from watch_duet import WORDS
from watched import tick
def search(a,b,L=32):
 U=[(a,b,())]
 for k in range(L):
  V=[]
  for x,y,w in U:
   if (x^y)&1:return k,x&1,y&1,w,sum(c<<i for i,c in enumerate(w))
   for c in ([1]if(x|y)&1 else [0,1]):V.append((tick(c,x),tick(c,y),w+(c,)))
  U=V
  if len(U)>500000:break
for a,b in [(1,2),(3,1),(0,1),(0,3),(2,3)]:
 print(a,b,search(WORDS[a],WORDS[b]))
