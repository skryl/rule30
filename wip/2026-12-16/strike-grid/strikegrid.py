from penta_toll_east_strike_port import *
from forward_loom_b75_meter import _custom
A=((1,0),)*2+tuple((k,0) for k in (0,0,1,6,0,2))
B=((1,36),(1,21))+((1,0),)*17+((0,0),)*5+((6,0),)
def stem(cards,y,backend='auto'):
    for op,extra in reversed(cards):
        pre,post=OPS[op]
        y=_custom(expand(pre),expand(post)+(SPIN,)*extra,1031+6*extra,y,backend)
    return y
def westgrid(y="",backend="auto"):
    n=len(y)
    for _ in range(21):
        y=load((CLOCK,),y,backend)
        y=put(y,136166,18,backend)
    y=load((317125,140453),y,backend)
    y=_custom((),(SPIN,)*5,1274,y,backend)
    print('end',len(y)-n,flush=True)
    y=stem(B,y,backend)
    y=_custom((SPIN,)*7,(SPIN,)*34,1247,y,backend)
    print('secondary',len(y)-n,flush=True)
    y=stem(A,y,backend)
    y=_custom(COMMANDS,(SPIN,)*34,1247,y,backend)
    print('primary',len(y)-n,flush=True)
    y=opening(y,backend)
    for _ in range(3):
        y=load((CLOCK,),y,backend)
        y=put(y,136166,18,backend)
    y=load(LOW,y,backend)
    assert len(y)==n+UNIT
    return y
if __name__=="__main__":
    y=westgrid()
    open("gridwest","w").write(y)
    for b in [0,1]:
        r=Row(y+bits(PACKETS[1],8)+"00000"+str(b)+"1",-len(y))
        pts=[(69108,168,1),(69537,0,8),(69556,-8,1),(70515,START,len(SPATIAL)),(182748,0,11),(183726,START,len(SPATIAL)),(509000,0,11),(524288,0,8)]
        raw=sample(r,pts)[1]
        print(b,[v if len(v)<12 else v==SPATIAL for v in raw],flush=True)
