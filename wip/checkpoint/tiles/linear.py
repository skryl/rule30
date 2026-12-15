from itertools import product
from collections import Counter

def hop(x):return x^(x>>1|x>>2)

def adv(x,k):
    for _ in range(k):
        x=hop(x)
    return x

def rot(x,k,m):
    for _ in range(k):
        x=hop(x|((x&3)<<m))&((1<<m)-1)
    return x

for m in range(2,19):
    ins=[x for x in range(1<<m) if rot(x,m,m)==x]
    good=[]
    M=(1<<m)-1
    for u in ins:
        a=u*sum(1<<(m*i) for i in range(4))
        for v in range(u+1,1<<m):
            if rot(v,m,m)!=u:continue
            # y(x,u,u)=x each x
            if adv(a^(u^v),m)&M !=v: continue
            if adv(a^((u^v)<<m),m)&M!=v: continue
            if adv(a^((u^v)<<(2*m)),m)&M!=u: continue
            for x,y,z in product((u,v),repeat=3):
                if adv(x+(y<<m)+(z<<(2*m)),m)&M!=(x^y^u):break
            else:good.append((hex(u),hex(v)))
    print(m,len(ins),good[:10],flush=True)
