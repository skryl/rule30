"""A synchronized generated Track branch using two odd multipliers."""
from collections import deque
from dataclasses import dataclass
from math import prod

from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.portal.queue_dial_portal import prepare, TOY, SEED
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import encode, table


@dataclass(frozen=True, repr=False)
class Schedule:
    raw: str
    rank: int
    stride: int
    rate: int
    other: int
    size: int
    common: int
    scale: int


def plan(w, v=SEED, payload=TOY):
    raw, _, k = prepare(w, v, payload)
    width = 8*len(raw)
    header = len("".join(table(payload)))
    cap = width+4+k*(header-1)
    u = (1 << (cap+4))+len(w)
    n = len(w)
    lo = 1+((n+1) << (k+2))
    hi = lo+(1 << (k+1))
    rate = prod(hi if b == "1" else lo for b in w)
    other = prod(lo if b == "1" else hi for b in w)
    size = ((u*(k+1)) << (k+2))-1
    return Schedule(raw, k, 1 << (width+header), rate, other,
                    size, (lo*hi)**n*size, lo**n*u)


def replay(w, v=SEED, payload=TOY, backend="auto"):
    s = plan(w, v, payload)
    q = deque(encode(s.raw))
    rules = table(payload)
    k = s.rank
    for i in range(k):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    if q.popleft() == "1":
        q.extend(rules[k % 8])
    a = age(k, tape)+((4*s.scale*k) << k)
    b = age(k+1, "".join(q))+((4*s.scale*(k+1)) << (k+1))
    actual = s.other*s.size
    if actual*s.rate != s.common or not a < 1+actual < b:
        raise AssertionError("outside the common appointment")
    difference = 1+actual-a-(1 << k)
    if difference < 0 or difference & ((4 << k)-1):
        raise AssertionError("lost the raw echo phase")
    contact = (s.rate+s.common) >> (k+1) & 1
    if contact != int(tape[0]) or contact != (s.rate-1) >> (k+1) & 1:
        raise AssertionError("generated vote and calibration disagree")
    if (s.rate+s.common) & ((2 << k)-1):
        raise AssertionError("misaligned contact")
    mode, event, _ = gate(contact, tape[:32], backend=backend)
    _, other, _ = gate(contact, tape[:32], backend=backend, flip=True)
    if (event, other) != ((43, None) if contact else (None, 43)):
        raise AssertionError("bad stationary receiver")
    return mode, k, (s.stride*s.common).bit_length(), event, other


if __name__ == "__main__":
    for label in ("00", "01", "10", "11"):
        print(label, *replay(label))
