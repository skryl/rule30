from drive import *
from collections import defaultdict,deque

def component(u):
    z=bits(u)
    n=len(u)
    seen=explore(z,n)
    rev=defaultdict(list)
    for a in seen:
        for b in run(a,n):
            rev[b].append(a)
    pre={z:None};Q=[z]
    for w in Q:
        for v in rev[w]:
            if v not in pre:
                pre[v]=w;Q.append(v)
    return {w:[c for c in run(w,n) if c in pre] for w in pre}

def shortest(g,a,b):
    dist={a:None};Q=[a]
    for w in Q:
        if w==b:
            path=[]
            while w:
                path.append(w);w=dist[w]
            return path
        for v in g[w]:
            if v not in dist:
                dist[v]=w;Q.append(v)
    raise ValueError

def tritfront(x,n):
    return ''.join(str(O((x|((x&1)<<n))>>i)) for i in range(n))
def rotate(x,n):
    return min((x>>i)|((x&((1<<i)-1))<<(n-i)) for i in range(n))

def cycles(g,p):
    done=set()
    for z,v in g.items():
        for y in v:
            seq=shortest(g,y,z)
            if any(r in done for r in seq) and len(v)==1:continue
            if len(v)==1:done.update(u for u in seq if len(g[u])==1)
            n=len(seq)
            phase=[sum(((a>>t)&1)<<i for i,(a,b) in enumerate(seq)) for t in range(p)]
            key=(n,min(rotate(x,n) for x in phase))
            # verify complete
            if n<=1:continue
            for i,x in enumerate(phase):
                assert G(x,n)==phase[(i+1)%p]
            yield key

def classes(entries):
    out=[]
    for k,line in enumerate(entries):
        p,s,m,u,v=line.split()
        g=component(u)
        cycles1=set(cycles(g,int(p)))
        print(k,p,s,len(cycles1),sum(1 for y in g.values() if len(y)>1),[z[0] for z in cycles1][:12],flush=True)
        for n,x in sorted(cycles1):
            w=[x]
            for _ in range(int(p)-1):w.append(G(w[-1],n))
            out.append((k,n,w))
    return out
if __name__=='__main__':
    out=classes(open('rings.out'))
    with open('states.txt','w') as f:
        for k,n,w in out:
            print(k,n,len(w),''.join(f"{x:0{n}b}"[::-1] for x in w),file=f)
