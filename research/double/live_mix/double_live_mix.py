"""Read mixed 2-to-3 and 3-to-2 quotient tables from one Rule 30 orbit."""

import argparse
from typing import NamedTuple

from research.double.live.double_live import seed
from research.double.live_scale.double_live_scale import _prefix_from_streams
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import STRIDE, WORD, levels


class Order(NamedTuple):
    divisor: int
    yes: int
    no: int

    def apply(self, x):
        q, rem = divmod(x, self.divisor)
        return (self.no, x) if rem else (self.yes, (5-self.divisor)*q)


CYCLE = (Order(2, 1, 2), Order(3, 0, 2), None)
STOP = (Order(2, 1, 3), Order(3, 2, 3), Order(3, 0, 3), None)


def unit(m, r):
    return 2*2**r*3**(2*(levels(m)-1)-r)


def geometry(count, m):
    if count < 1:
        raise ValueError("expected at least one control label")
    stretch = unit(m, levels(m)-1)
    headers = (count+2)*count
    width = stretch*(m+1)
    return stretch, headers, width, count*levels(m)


def ruler(program, m):
    """The entire program, including both targets of every line."""
    count = len(program)
    s, _, width, horizon = geometry(count, m)
    out = []
    for op in program:
        if op is None:
            out.append("10"+"00"*(count+1))
            continue
        if op.divisor not in (2, 3) or not 0 <= op.yes < count or not 0 <= op.no < count:
            raise ValueError("invalid mixed instruction")
        out.append("00"+("10" if op.divisor == 2 else "00"))
        out.extend(str(int(op.yes == i))+str(int(op.no == i)) for i in range(count))
    data = []
    for j in range(width):
        x, i = divmod(j, s)
        # All displacements outside the legal range use truncated subtraction.
        active = ((s*x) >> (i//2+1)) // 3**max(0, 2*(levels(m)-1)-i//2)
        data.append("11" if active % (2+i % 2) == 0 else "01")
    return ("".join(out)+"".join(data)*2)*horizon


def operand(count, m, n):
    """Both scans repeat the same strict and inclusive unary tests."""
    s, _, width, horizon = geometry(count, m)
    if not 0 <= n <= m:
        raise ValueError("operand outside capacity")
    headers = ("10"+"00"*(count+1))*count
    data = "11"*(s*n)+"10"+"00"*(width-s*n-1)
    return (headers+data*2)*horizon


def install(program, m, n, word=0):
    return seed(ruler(program, m), operand(len(program), m, n), word)


class Event(NamedTuple):
    tick: int
    q: int
    x: int
    line: Order | None
    branch_tick: int | None = None
    ok: bool | None = None
    scratch: int | None = None
    target: int | None = None


def read(row, slots, backend):
    """Sample the relevant raw sites for all possible choices."""
    windows = ((STRIDE*j+dt, pos, length) for j in range(slots)
               for dt, pos, length in ((0, -123, 67), (58, 1, 1),
                                       (59, -64, len(WORD)), (122, 1, 1)))
    _, raw = sample(row, windows, backend)
    return list(zip(raw[::4], raw[1::4], raw[2::4], raw[3::4]))


def observe(count, m, q, row, backend="auto"):
    """Fixed-window readings with no program or operand arguments."""
    _, headers, width, horizon = geometry(count, m)
    if not 0 <= q < count:
        raise ValueError("invalid initial label")
    period = headers+2*width
    raw = read(row, period*horizon, backend)

    def positive(i):
        bits = raw[i][0]
        return (bits[0] == "1") ^ (bits[66] == "1" or bits[2] == "0")

    def target(j, arm):
        hits = [i for i in range(count) if raw[j+2+i][arm] == "1"]
        if len(hits) != 1:
            raise AssertionError(("invalid target", j, hits))
        return hits[0]

    visits = []
    r = levels(m)-1
    for turn in range(horizon):
        header = turn*period+q*(count+2)
        data = turn*period+headers
        stop = raw[header][2] == WORD
        if stop != (raw[header][1] == "1"):
            raise AssertionError(("invalid stop marker", header))
        step = unit(m, r)
        x = next(i for i in range(width//step+1) if not positive(data+step*i))
        tick = STRIDE*header+59
        if stop:
            visits.append(Event(tick, q, x, None))
            break
        d = 2 if raw[header+1][1] == "1" else 3
        line = Order(d, target(header, 1), target(header, 3))
        contact = data+step*x
        selector = contact+2*r+d-2
        ok = raw[selector][1] == "1"
        rem = x % d
        scratch = next(i for i in range(width//(step*d)+1)
                       if not positive(data+width+step*(rem+d*i)))
        label = line.yes if ok else line.no
        visits.append(Event(tick, q, x, line, STRIDE*selector+58, ok, scratch, label))
        if ok and x:
            r += 1 if d == 2 else -1
        q = label
    return visits


def replay(program, m, n, q=0, *, word=0, backend="auto"):
    """Compare the complete sampled trace with the ordinary source macros."""
    first = ruler(program, m)
    second = operand(len(program), m, n)
    row = _prefix_from_streams(first, second, word, STRIDE*(len(first)//2))
    visits = observe(len(program), m, q, row, backend)
    x = n
    for v in visits:
        if (v.q, v.x, v.line) != (q, x, program[q]):
            raise AssertionError(("configuration", v, q, x, program[q]))
        if v.line is None:
            break
        d = v.line.divisor
        if (v.ok, v.scratch) != (x % d == 0, x//d):
            raise AssertionError(("divisibility", v))
        q, x = v.line.apply(x)
        if q != v.target:
            raise AssertionError(("successor", v))
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--cycle", action="store_true")
    args = parser.parse_args()
    for event in replay(CYCLE if args.cycle else STOP,
                        args.n if args.capacity is None else args.capacity, args.n):
        print(event)
