"""A data-dependent raw Track date and one common stationary opportunity."""
from collections import deque
from dataclasses import dataclass
from itertools import product

from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.factor.queue_dial_factor import plan
from research.queue_dial.portal.queue_dial_portal import prepare
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import encode, table, turn


@dataclass(frozen=True, repr=False)
class Train:
    rank: int
    period: int
    early: int     # in periods
    scale: int
    gate_tick: int
    verdict: int
    backend: str


def labels(u, x):
    if len(u) % 2 or set(u+x)-set("01"):
        raise ValueError("need even prefix length and binary letters")
    return u+"".join("0011" if b == "0" else "1100" for b in x)


def replay(u, x, v="1", payload="01", backend="auto"):
    w = labels(u, x)
    s = plan(w, v, payload)
    raw, h, rank = prepare(w, v, payload)
    rules = table(payload)
    q = deque(encode(raw))
    for i in range(rank):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    _, generated = turn(payload, turn(payload, (False, raw)))
    cursor = (1 << (h+2))*v.index("1")+(1 << (h+1))
    if not tape.startswith(encode(generated[cursor:])):
        raise AssertionError("missing generated suffix")
    m = len(payload)//2
    blank = "0"*(2*m)
    imprint = "".join(payload+blank if b == "0" else blank+payload for b in x)
    if not generated.endswith(imprint+"0"*((1 << h)-2*m*len(w))):
        raise AssertionError("missing data blocks")
    verdict = int(tape[0])
    start = age(rank, tape)+((4*s.scale*rank) << rank)-1
    early = start+(1 << rank)
    late = s.other*s.size
    if not start < early < late or (late-early) % (4 << rank):
        raise AssertionError("bad raw echo timing")
    if verdict != u.count("1") % 2:
        raise AssertionError("wrong generated decision")
    mode, event, _ = gate(verdict, tape[0:32], backend=backend)
    if event != (43 if verdict else None):
        raise AssertionError("bad reduced receiver")
    return Train(rank, s.stride*s.rate, early, s.scale, s.common*s.stride, verdict, mode)


def batch(u, size, backend="auto"):
    times = set()
    ref = None
    for word in product("01", repeat=size):
        train = replay(u, "".join(word), backend=backend)
        key = train.rank, train.period, train.scale, train.gate_tick, train.verdict
        if ref is not None and ref != key:
            raise AssertionError("clock changed")
        ref = key
        times.add(train.early)
    if len(times) != 1 << size:
        raise AssertionError("two equal dates")
    return train.backend, train.rank, len(times), train.gate_tick.bit_length(), train.verdict


if __name__ == "__main__":
    for prefix in ("00", "01"):
        print(prefix, *batch(prefix, 3))
