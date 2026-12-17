"""A lap addresses two independent amounts, with unary lengths and parity bits."""

import argparse
from dataclasses import dataclass, replace
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 512


def _gates(q, a, b, u):
    return q | int(a == b), (a | b) if q else 1 ^ u ^ (a & b)


@dataclass(frozen=True)
class Counts:
    a: int
    b: int
    q: int = 0
    half: int = 0
    u: int = 0
    w: int = 0

    def __post_init__(self):
        if min(self.a, self.b) < 0 or any(i not in (0, 1) for i in (self.q, self.half, self.u, self.w)):
            raise ValueError("use nonnegative amounts and binary controls")

    @property
    def left(self):
        return -1024*(self.a+1) - PERIOD*self.half*(1-2*self.q)

    @property
    def right(self):
        return 1024*(self.b+1) + PERIOD*self.half*(2*self.q-1)

    @property
    def bits(self):
        return self.q, self.a % 2, self.b % 2, self.u, self.w

    def step(self):
        du, dw = _gates(*self.bits[:4])
        return Counts(self.a+1-self.q, self.b+self.q, 1-self.q, 1-self.half,
                      self.u ^ du, self.w ^ dw)

    def prior(self):
        q, a, b = 1-self.q, (self.a % 2) ^ self.q, (self.b % 2) ^ (1-self.q)
        u = self.u ^ (q | int(a == b))
        w = self.w ^ _gates(q, a, b, u)[1]
        return q, a, b, u, w


def _block(bits):
    return "".join(map(str, reversed(bits)))+"0"*12+"1"*6


def seed(s, lead=False):
    """Optionally include the lap whose write selects the first operation."""
    lo = s.left + PERIOD*lead
    base = s.right - PERIOD*lead
    return Row("1"+"0"*(base-18-lo)+_block(s.prior() if lead else s.bits), lo)


def _edges(row):
    if row.left != "0" or row.right != "0" or "1" not in row.data:
        raise ValueError("expected a finite, nonempty row on zero backgrounds")
    return row.start + row.data.index("1"), row.start + row.data.rindex("1")-5


def _read(distance, parity):
    base = max(0, (distance-1024)//1024)
    return base + ((base % 2) ^ parity)


def decode(row):
    """Only the observed row is needed. Distances use the fixed site zero."""
    lo, base = _edges(row)
    if (lo % 1024 not in (0, 512) or (base+lo) % 1024 or
            any(row[base+i] != int(i >= 0) for i in range(-12, 6))):
        raise ValueError("incomplete header or misaligned endpoints")
    q, a, b, u, w = (row[base-j] for j in range(13, 18))
    return Counts(_read(-lo, a), _read(base, b), q, int(base % 1024 == 512), u, w)


def extend(row, da=0, db=0):
    """Independent changes on a boundary row. No change during ordinary replay."""
    if da < 0 or db < 0:
        raise ValueError("extensions must be nonnegative")
    st = decode(row)
    x = list(row.data.strip("0"))
    if da:
        x[-20] = str((st.a+da) % 2)
        x[:0] = "1"+"0"*(1024*da-1)
    if db:
        x.extend("0"*(1024*db-23)+_block(replace(st, a=st.a+da, b=st.b+db).bits))
    return Row("".join(x), st.left-1024*da)


@lru_cache(maxsize=1)
def _driver():
    # Upper suffix expected at 16-tick launches, independent of amounts.
    x = 0x3f << 12
    result = []
    for _ in range(32):
        result.append(f"{x:018b}"[::-1])
        for _ in range(16):
            x ^= (x >> 1) | (x >> 2)
    if x != 0x3f << 12:
        raise AssertionError("bad driver")
    return result


def replay(s, steps=6, *, lead=True, flip=False, backend="auto", row=None):
    """Check one orbit. The diagnostic flips one site at tick 186."""
    if steps < 1 or (flip and (not lead or s.half)) or (row is not None and lead):
        raise ValueError("use positive steps and a lead-in at an even phase for a flip")
    x = seed(s, lead) if row is None else row
    radius = max(abs(x.start), abs(x.start+len(x.data)-1))
    first = PERIOD*lead
    base = s.right-first
    edit = (186, base+186-13) if flip else None
    requests = []
    for t in range(0, first+steps*PERIOD, 16):
        requests.append((t, base+t-12, 18))
        if t % PERIOD == 0:
            requests.extend((t+i, base+t+i-13, 1) for i in (7, 186))
    for i in range(steps+1):
        t = first+PERIOD*i
        requests.append((t, -radius-t, 2*(radius+t)+1))
    requests.sort()
    used, values = sample(x, requests, backend, flip=edit)
    data = dict(zip(requests, values))
    for t in range(0, first+steps*PERIOD, 16):
        word = data[t, base+t-12, 18]
        if word != _driver()[(t//16) % 32] or (("1" not in word[:12]) != (t % PERIOD == 0)):
            raise AssertionError(("upper transfer", t, word))
    if lead:
        if any(int(data[i, base+i-13, 1]) != s.q for i in (7, 186)):
            raise AssertionError("lap write did not return")
    log = []
    expected = s
    for i in range(steps+1):
        t = first+PERIOD*i
        y = Row(data[t, -radius-t, 2*(radius+t)+1], -radius-t)
        st = decode(y)
        if i == 0 and flip:
            expected = replace(s, q=1-s.q, w=st.w)
        if st != expected or _edges(y) != (st.left, st.right):
            raise AssertionError((t, st, expected))
        log.append(st)
        expected = st.step()
        if i < steps and any(int(data[t+j, base+t+j-13, 1]) != expected.q for j in (7, 186)):
            raise AssertionError(("direction", t))
    return used, log


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--address", type=int, default=0, choices=(0, 1))
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--flip", action="store_true", help="diagnostic, flip the returning lap bit")
    args = parser.parse_args()
    try:
        engine, events = replay(Counts(args.a, args.b, args.address), args.steps, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(engine, "diagnostic" if args.flip else "ordinary")
    print("tick     A     B    next    QABUW    left   rightmost")
    for i, r in enumerate(events):
        bits = "".join(map(str, r.bits))
        print(f"{(i+1)*PERIOD:4} {r.a:5} {r.b:5} {'AB'[r.q]:>7} {bits:>8} {r.left:7} {r.right+5:11}")
