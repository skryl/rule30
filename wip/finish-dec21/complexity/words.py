from pair import *
src=[]
ds=complete(H)
words=pin()[10]
for h in H:
 a,b=ds[h]
 assert good(a,b)==h
 e=sum("01X".index(b)<<(2*i) for i,b in enumerate(words[h]))
 p=sum(z<<(3*i) for i,z in enumerate(h))
 q=','.join(str(H.index(y))for x in zip(a,b) for y in x)
 src.append(f"  ⟨{e:#07x}, {p:#06x}, {q}⟩")
open("arr","w").write(',\n'.join(src))
