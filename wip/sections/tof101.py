from phasesingle import S,sw,E
def delay(w):
 return 101 * (1<<(4*((w+4)//4)+1))
def distance(t):
 return (9*t+22)//10
def test(k=1,dt=None):
 t=delay(k) if dt is None else dt
 d=distance(t)
 print('t',t,'d',d,'w',k,'phase',(1+d)%101)
 for b in range(2):
  for a in range(2):
   for c in range(2):
    init=sw(1-k,2*t+k+10)
    lo=(1<<k)-1
    x=((init>>k)&~3 |c|(a<<1)|(b<<d))<<k | lo
    z=(x>>k)&0xffff
    for _ in range(t):x=E(x)
    low=x&lo
    got=(x>>k)&3
    print(b,a,c,'got',got,'low',hex(low),'expected',(c^(a&b))|(a<<1), 'ok' if got==((c^(a&b))|(a<<1)) and low==lo else 'bad')
if __name__=='__main__':
 test(0,202)
 test(3,3232)
