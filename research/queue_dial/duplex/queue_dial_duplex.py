"""A timed voltage vote on the eight-phase 00110 Track interpreter."""
from research.queue_dial.depth.queue_dial_depth import age
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import encode, trace, turn

P = "00110"


def source(m, a, b, pad="0"):
    if m < 0 or any(x not in "01" for x in (a, b, pad)):
        raise ValueError("invalid dimensions or inputs")
    return "".join(c+pad*((1 << m)-1) for c in "0010001000"+a+"000"+b+"00")


def calendar(w):
    n = len(w)//17
    j = 40*len(w)+566
    t = (2052 << j)+(int(w[10*n]) << (j+1))+(int(w[14*n]) << (j+1))
    return j, t-age(0, encode(w))


def replay(m, a, b, pad="0", backend="auto"):
    w = source(m, a, b, pad)
    j, trial = calendar(w)
    q = dict(trace(P, w, j+10))
    tape = q[j]
    actual = age(j, tape)+(1 << j)-age(0, encode(w))
    turns, extra = divmod(actual-trial, 4 << j)
    if extra or turns < 0 or (turns == 0) != (a != b):
        raise AssertionError("bad period projection")
    seen = set()
    state = False, w
    while state[1] and state not in seen:
        seen.add(state)
        state = turn(P, state)
        if len(seen) > m+12:
            raise AssertionError("missing cycle")
    if bool(state[1]) != (a == b) or (not q[j+10]) != (a != b):
        raise AssertionError("unexpected source result")
    high = int(tape[0])
    mode, event, _ = gate(high, q[j], backend=backend)
    _, other, _ = gate(high, q[j], backend=backend, flip=True)
    if (event, other) != ((43, None) if a != b else (None, 43)):
        raise AssertionError("wrong stationary event")
    return mode, j, turns, event, other


if __name__ == "__main__":
    for x in "01":
        for y in "01":
            print(x+y, *replay(0, x, y))
