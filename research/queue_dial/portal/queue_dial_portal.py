"""A live one-sided alarm at a generated Track branch, with a toy continuation."""
from collections import deque

from research.forward_loom.b67_parity.forward_loom_b67_parity import SEED, TOY, pairs
from research.queue_dial.depth.queue_dial_depth import age
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import encode, table, turn


def prepare(w, v=SEED, payload=TOY, h=None):
    """Fixed dimensions from the continuation and the prefix width."""
    m = len(payload)//2
    j = payload.rfind("1")
    n = len(w)
    if n % 2 or set(w+v+payload)-set("01") or len(payload) != 2*m or j < m or "1" not in v:
        raise ValueError("need even label length, valid pulse and a nonempty marker")
    need = 2*m*n+3*m
    if h is None:
        h = (need-1).bit_length()
    if h < 0 or 1 << h < need:
        raise ValueError("insufficient stride")
    stride = 1 << (h+2)
    left = stride//2-m*n-j
    right = (1 << h)-2*m*n
    tile = "0"*left+"1"+"0"*(stride-left-2*m)
    center = "".join(tile if b == "1" else "0"*stride for b in v)
    original = "".join("1" if b == "1" else "0"*(2*m) for b in w)
    opposite = "".join("1" if b == "0" else "0"*(2*m) for b in w)
    raw = pairs(original+pairs(center)+opposite+"0"*(2*right))+"0"
    width = (2*m+1)*n+2*len(center)+2*right
    cost = 20*(3*width+2)+8*(2*m-1)*(n+2*center.count("1"))
    k = cost+8*(stride*v.index("1")+stride//2)
    return raw, h, k


def replay(w, v=SEED, payload=TOY, backend="auto"):
    raw, h, k = prepare(w, v, payload)
    rules = table(payload)
    initial = encode(raw)
    cap = len(initial)+4+k*(len("".join(rules))-1)
    u = (1 << (cap+4))+len(w)
    scale = 4*u*k+4*u+7+2*w.count("1")
    contact = (scale+1) << k
    q = deque(initial)
    for i in range(k):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    if q.popleft() == "1":
        q.extend(rules[k % 8])
    start = age(k, tape)+((4*u*k) << k)
    stop = age(k+1, "".join(q))+((4*u*(k+1)) << (k+1))
    if not start < contact < stop or (contact-start-(1 << k)) & ((4 << k)-1):
        raise AssertionError("outside the active window or off the voltage ray")
    state = False, raw
    for _ in range(h+4):
        state = turn(payload, state)
    out = "".join(payload if b == "1" else "0" for b in v)
    pulse = int(tape[0])
    if state != (False, "0"*len(v) if pulse else out) or pulse != w.count("1") % 2:
        raise AssertionError("wrong branch")
    mode, event, _ = gate(pulse, tape[:32], backend=backend)
    _, other, _ = gate(pulse, tape[:32], backend=backend, flip=True)
    if (event, other) != ((43, None) if pulse else (None, 43)):
        raise AssertionError("wrong stationary event")
    return mode, k, pulse, event, other, state[1]


if __name__ == "__main__":
    for x in ("00", "01", "10", "11"):
        print(x, *replay(x))
