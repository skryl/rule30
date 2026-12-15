def step(A,B,P):
    if B==0:
        raise ValueError
    W=(1<<P)-1
    s = 1
    x=A^B
    y=W^B
    while y:
        x^=y & ((x<<s)|(x>>(P-s)))
        y&= ((y<<s)|(y>>(P-s)))
        if not y: break
        s<<=1
    return (x<<1)&W|(x>>(P-1))
def load(A,P,fr=0):
    if A.bit_count()%2:
        A |= A<<P
        P*=2
    if fr: A^=1
    s=1
    while s<P:
        A^=A<<s
        s<<=1
    return ((A<<1)&((1<<P)-1))|fr,P
def word(A,P):
    return f'{A:0{P}b}'[::-1]
def walk(A,P,fr=0,n=100000,trace=False):
    if not A: return
    B,P=load(A,P,fr)
    A=0
    seen=set()
    for i in range(1,n):
        if trace and i<20: print(i,word(A,P),word(B,P))
        if not B:
            return i,A,P
        if (A,B) in seen:
            return
        seen.add((A,B))
        A,B=B,step(A,B,P)
def path(A,P,n=1000):
    seen=set()
    d=0
    for j in range(n):
        print(j,d,P,A.bit_count(),word(A,P)[:64])
        if (A,P) in seen: break
        seen.add((A,P))
        r=walk(A,P,n=50000)
        if r is None: break
        dd,A,P=r
        d+=dd
if __name__=='__main__':
    path(1,1)
