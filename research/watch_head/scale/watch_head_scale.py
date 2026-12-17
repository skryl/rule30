"""Test equality of arbitrary U+1 and V after two retained record writes."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.cascade.watch_head_cascade import _wind
from research.watch_head.rates.watch_head_rates import SITE, STRIDE, TICK, WIDTH, State, port, rates, seed as register

LAUNCH = 2*TICK+1
GLYPH = port((0, 0, 0, 0, 0))[-14:]


def start(u):
    return 624+2048*((u+1)//2)


@dataclass(frozen=True)
class Input:
    u: int
    v: int
    a: int = 0
    b: int = 0
    k: int = 1
    payload: str = ""

    def __post_init__(self):
        if min(self.u, self.v, self.a, self.b) < 0 or self.k not in (0, 1):
            raise ValueError("use nonnegative amounts and a bit k")
        binary(self.payload)

    @property
    def state(self):
        parity = 1-(self.u % 2)
        return State(2*self.a+parity, 2*self.b+parity, self.u, self.v)

    @property
    def source(self):
        return start(self.u)+2*TICK-26

    @property
    def marker(self):
        return -2070-2048*(self.v//2)

    def edits(self):
        return {"x": (LAUNCH-1, self.source), "y": (LAUNCH-1, self.source+1)}


@lru_cache(maxsize=32)
def seed(c):
    """Compile the two lengths independently and rewind a single receiver."""
    upper = register(c.state, c.payload)
    high = upper.data[1:]
    width = c.source-(c.marker-17)
    at_end = _wind(0x202c1+c.k, width, 1, 1) | (1 << width)
    fixed = int(high[:4*TICK][::-1], 2)
    lower = _wind(at_end, width+1, 2*TICK, fixed)
    return Row(f"{lower:0{width+1}b}"[::-1]+high, c.marker-17-LAUNCH,
               "0", upper.right)


def decode(row):
    """Find the last controller suffix. The whole lower receiver may be arbitrary."""
    at = row.data.rfind(GLYPH)
    if at < 12:
        raise ValueError("no port")
    z = at+14+row.start
    bits = tuple(row[z-26+i] for i in range(5))
    if row.data[at-12:at+14] != port(bits):
        raise ValueError("incorrect controller")
    marks = []
    for lane in range(4):
        ray = z+WIDTH*lane+SITE
        for j in range(ray, row.start+len(row.data), STRIDE):
            if row[j]:
                marks.append((j-ray)//STRIDE)
                break
        else:
            raise ValueError("missing marker")
    distance = z-start(marks[2])
    if distance < 0 or distance % TICK:
        raise ValueError("wrong displacement")
    amounts = []
    for i, c in enumerate(rates(bits)):
        w = distance+STRIDE*marks[i]
        base = (92*w+(93*c-92)*distance)//273792
        amounts.append(base+(bits[i] ^ (base % 2)))
    return State(*amounts, bits[4])


@dataclass(frozen=True)
class Trace:
    before: State
    first: State
    second: State
    pulse: int
    at: int
    triple: str
    decision: int
    write: tuple | None
    last: State | None


def replay(c, *, backend="auto", flip=None):
    if flip is not None and flip not in c.edits():
        raise ValueError("flip x or y")
    row = seed(c)
    # This is a finite replay horizon. The report itself is the first nonzero
    # triple from a fixed launch time and uses no predicted meeting time.
    bound = LAUNCH+min(-c.marker, c.source)+12
    visits = [0, TICK, 2*TICK]
    if flip is None:
        visits.extend(range(3*TICK, bound+1, TICK))
    full = [(t, row.start-t-5, len(row.data)+2*t+10) for t in visits]
    packet = (LAUNCH, c.marker-17, c.source-c.marker+28)
    detector = [(t, -1, 3) for t in range(LAUNCH, bound+1)]
    windows = full+[packet]+detector
    if -c.marker <= c.source:
        windows.append((LAUNCH-c.marker+10, -7, 4))
    windows.sort()
    used, raw = sample(row, windows, backend, flip=c.edits().get(flip))
    seen = dict(zip(windows, raw))
    current = c.state
    decoded = []
    for w in full:
        d = decode(Row(seen[w], w[1]))
        if d != current:
            raise AssertionError(("amounts", w[0], d, current))
        decoded.append(d)
        current = current.next()
    old, first, second = decoded[:3]
    if first.bits[:2] != (1, 0) or second.bits[:2] != (1-first.pick,)*2:
        raise AssertionError("parity route")
    if (first.u, first.v) != (old.u+1, old.v):
        raise AssertionError("upper increment")
    launch = seen[packet]
    if int(launch[:18][::-1], 2) != 0x202c1+c.k or "1" in launch[18:-11]:
        raise AssertionError("disturbed receiver")
    x = second.bits[0] ^ (flip == "x")
    y = second.bits[1] ^ (flip == "y")
    pulse = int(launch[-11])
    if pulse != 1 ^ (x | y) or "1" not in launch[-11:]:
        raise AssertionError("missing launch")
    event = next((w for w in detector if seen[w] != "000"), None)
    if event is None:
        raise AssertionError("no report")
    t, _, _ = event
    triple = seen[event]
    if triple not in ("100", "001", "101"):
        raise AssertionError(("bad report", triple))
    decision = int(triple == "101")
    if decision == int(seen[t+1, -1, 3][1]):
        raise AssertionError("center gate")
    if flip is None and decision != (first.u == first.v):
        raise AssertionError("full equality")
    if decision != (c.source == -c.marker and pulse):
        raise AssertionError("edited signal")
    write = None
    if -c.marker <= c.source:
        if t != LAUNCH-c.marker-1:
            raise AssertionError("unexpected packet time")
        write = c.k ^ (1-decision), decision
        if seen[t+11, -7, 4] != f"1{write[0]}{write[1]}0":
            raise AssertionError("wrong records")
    elif t != LAUNCH+c.source+launch[-11:].index("1")-1 or triple != "001":
        raise AssertionError("unexpected right arrival")
    return used, Trace(old, first, second, pulse, t, triple, decision, write,
                       None if flip else decoded[-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("u", type=int)
    parser.add_argument("v", type=int)
    parser.add_argument("--a", default=0, type=int)
    parser.add_argument("--b", default=0, type=int)
    parser.add_argument("--k", default=1, type=int)
    parser.add_argument("--data", default="")
    parser.add_argument("--flip", choices=("x", "y"))
    args = parser.parse_args()
    try:
        case = Input(args.u, args.v, args.a, args.b, args.k, args.data)
        engine, log = replay(case, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(engine, "diagnostic" if args.flip else "ordinary")
    for n, s in enumerate((log.before, log.first, log.second)):
        print(f"tick {TICK*n:<7} A={s.a} B={s.b} U={s.u} V={s.v}")
    if args.flip:
        tick, site = case.edits()[args.flip]
        print(f"edit after sample at tick {tick}, site {site}")
    print(f"tick {LAUNCH:<7} send={log.pulse}")
    print(f"tick {log.at:<7} first report {log.triple}, decision={log.decision}")
    if log.write is not None:
        print(f"tick {log.at+11:<7} write={log.write[0]}{log.write[1]}")
