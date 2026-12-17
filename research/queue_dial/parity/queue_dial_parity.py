"""Eight-phase generated parity, exact strobe checks and short receiver tests."""
from collections import deque

from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.duplex.queue_dial_duplex import P
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import encode, table, turn

UNIT = 1 << 56


def source(x):
    n = len(x)
    if n < 2 or n & (n-1) or any(b not in "01" for b in x):
        raise ValueError("expected a power-of-two bit string of length at least two")
    m = 16*n
    fixed = "0"*(m-2)+"1"+"0"*(m-3)
    edge = "0"*m+fixed+"0"*(2*m)+fixed+"0"*(2*m)
    front = "0"*(4*n)+x+"0"*(7*n+2)
    rear = x.translate(str.maketrans("01", "10"))+"0"*(7*n-2)
    z = edge+front+"1000"*n+rear+"0"*(6*m)
    return "".join("00"+b+"0" for b in z)+"0"


def scale(x):
    j = 42624*len(x)-290
    return j, 4*UNIT*j+UNIT+7+2*x.count("1")


def calendar(x):
    j, c = scale(x)
    return j, ((c+1) << j)-age(0, encode(source(x)))


def collapse(x):
    w = source(x)
    n = len(x)
    state = False, w
    for _ in range(2):
        state = turn(P, state)
    phase, v = state
    if phase or len(v) != 272*n:
        raise AssertionError("wrong first generation")
    return v[::16*n]


def stamp(k, tape):
    return age(k, tape)+((4*UNIT*k) << k)


def replay(x, backend="auto"):
    w = source(x)
    initial = encode(w)
    start = age(0, initial)
    j, test = calendar(x)
    q = deque(initial)
    rules = table(P)
    for k in range(j+10):
        if k in (j, j+1):
            tape = "".join(q)
            if k == j:
                pin = tape
                a = stamp(k, tape)-start
            else:
                b = stamp(k, tape)-start
        if q.popleft() == "1":
            q.extend(rules[k % 8])
    if not a < test < b:
        raise AssertionError("outside live command")
    turns, excess = divmod(test-a-(1 << j), 4 << j)
    if turns < 0 or excess:
        raise AssertionError("failed to meet the voltage ray")
    parity = x.count("1") % 2
    if (not q) != bool(parity) or int(pin[0]) != parity:
        raise AssertionError("wrong vote")
    mode, event, _ = gate(int(pin[0]), pin, backend=backend)
    _, other, _ = gate(int(pin[0]), pin, backend=backend, flip=True)
    if (event, other) != ((43, None) if parity else (None, 43)):
        raise AssertionError("wrong stationary event")
    return mode, j, turns, len(pin), event, other


if __name__ == "__main__":
    for w in ("00", "01", "1100", "10101001"):
        print(w, *replay(w))
