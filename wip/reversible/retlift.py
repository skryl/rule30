def encode(u):
    p,B,C=u
    return ''.join('C' if (C>>j)&1 else 'B' if (B>>j)&1 else 'A' for j in range(p))
def lift(u,d):
    p,B,C=u
    D=B^C
    if D.bit_count()%2:
        D^=D<<p
        C^=C<<p
        p*=2
    E=D
    k=1
    while k<p:
        E^=E<<k
        k*=2
    X=((E<<1)^-d)&((1<<p)-1)
    return p,C&~X,X
def down(u,w):
    for d in w:
        u=lift(u,int(d))
    return u
def norm(u):
    p,B,C=u
    K=1<<p
    M=K-1
    # want least pair in cyclic shifts
    return min((p,(B>>j)|((B<<(p-j))&M),(C>>j)|((C<<(p-j))&M)) for j in range(p))
def reps(n):
    S={(1,0,0)}
    for i in range(n):
        S={lift(u,d) for u in S for d in range(2)}
    return S
def fold(u,k):
    p,B,C=u
    if p<k:return 0
    while p>k:
        p//=2
        B^=B>>p
        C^=C>>p
    return (B&((1<<k)-1)) + ((C&((1<<k)-1))<<k)
def span(vs):
    b={}
    for v in vs:
        while v:
            h=v.bit_length()
            if h in b:v^=b[h]
            else:b[h]=v;break
    return b
def ranks(S,lim=7):
    return [len(span(fold(u,1<<k) for u in S)) for k in range(lim)]
def rotate(u,j=1):
    p,B,C=u
    M=(1<<p)-1
    return p, (B>>j)|((B<<(p-j))&M), (C>>j)|((C<<(p-j))&M)
if __name__=='__main__':
    print('n, size, maxp, ranks')
    import sys,random
    n=int(sys.argv[1]) if len(sys.argv)>1 else 12
    for i in range(n+1):
        S=reps(i)
        print(i,len(S),max(x[0] for x in S),ranks(S))
    for w in ['0','1','00','01','10','11']+['0'*k for k in [4,8,16,24]] + ['1'*k for k in [4,8,16,24]] + [''.join(random.choice('01') for _ in range(k)) for k in [4,8,16,24]]:
        R=set(down(u,w) for u in S)
        print(w,len(R),max(x[0] for x in R),ranks(R),flush=True)
