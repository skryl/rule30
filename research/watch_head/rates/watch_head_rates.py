"""Four growing amounts, a parity-controlled write and a retained payload."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quad.hidden.quad_hidden import SITE, WIDTH, WORDS
from research.general.rule30.rule30 import Row, binary

TICK = 736
STRIDE = WIDTH*8
BASE = 0x2dfde0


@dataclass(frozen=True)
class State:
    a: int
    b: int
    u: int
    v: int
    hand: int = 0

    def __post_init__(self):
        if min(self.amounts) < 0 or self.hand not in (0, 1):
            raise ValueError("use four nonnegative amounts and one hand bit")

    @property
    def amounts(self):
        return self.a, self.b, self.u, self.v

    @property
    def bits(self):
        return tuple(n % 2 for n in self.amounts)+(self.hand,)

    @property
    def pick(self):
        _, _, q, r, s = self.bits
        return int(q == r) if s else q

    @property
    def rates(self):
        return rates(self.bits)

    def next(self):
        return State(self.a+self.pick, self.b+1-self.pick,
                     self.u+1-self.hand, self.v+self.hand, 1-self.hand)


def rates(bits):
    _, _, q, r, s = bits
    m = q ^ r ^ s
    return 1+2*m, 3-2*m, 2, 2


def port(bits):
    w = BASE+sum(b << i for i, b in enumerate(bits))
    return f"{w:026b}"[::-1]


def seed(state, payload=""):
    """Eight records per group. Each of lanes 0 through 3 holds one marker."""
    binary(payload)
    count = max(*state.amounts, len(payload))+1
    high = [WORDS[0]]*(8*count)
    for lane, value in enumerate(state.amounts):
        high[8*value+lane] = WORDS[1]
    for j, bit in enumerate(payload):
        high[8*j+7] = WORDS[int(bit)]
    return Row("1"+port(state.bits)+"".join(high), -27, "0", WORDS[0])


def origin(row):
    if "1" not in row.data:
        raise ValueError("missing left edge")
    z = -27-row.start-row.data.index("1")
    if z < 0 or z < row.start+26 or z+STRIDE > row.start+len(row.data):
        raise ValueError("incomplete observation window")
    return z


def decode(row):
    """Read one ordinary row with a window including the left edge and all markers."""
    z = origin(row)
    bits = tuple(row[z-26+i] for i in range(5))
    if row.data[z-26-row.start:z-row.start] != port(bits):
        raise ValueError("missing controller")
    out = []
    for i, c in enumerate(rates(bits)):
        offset = i*WIDTH+SITE
        for j in range(z+offset, row.start+len(row.data), STRIDE):
            if row[j]:
                d = j-offset
                base = (92*d+(93*c-92)*z)//273792
                out.append(base+((base % 2) ^ bits[i]))
                break
        else:
            raise ValueError("missing marker")
    return State(*out, bits[4])


def data(row, length):
    z = origin(row)
    j = z+7*WIDTH+SITE
    if length < 0 or (length and j+(length-1)*STRIDE >= row.start+len(row.data)):
        raise ValueError("payload outside the window")
    return "".join(str(row[j+k*STRIDE]) for k in range(length))


def replay(state, steps, payload="", backend="auto"):
    """Decode every visit and verify return of every installed record."""
    if steps < 1:
        raise ValueError("use at least one step")
    row = seed(state, payload)
    windows = [(t, row.start-t-8, len(row.data)+2*t+16) for t in range(0, TICK*steps+1, TICK)]
    used, observed = sample(row, windows, backend)
    result = []
    for (t, j, _), w in zip(windows, observed):
        current = Row(w, j)
        z = origin(current)
        if z != t or current.data[z-j:-8] != row.data[27:]:
            raise AssertionError(("hidden tape", t))
        if data(current, len(payload)) != payload:
            raise AssertionError(("spare data", t))
        got = decode(current)
        if got != state:
            raise AssertionError((t, got, state))
        result.append(got)
        state = state.next()
    return used, result


def compare(state, visit=1, payload="", backend="auto"):
    """A separate experiment flips only the just-written upper site."""
    if visit < 1:
        raise ValueError("choose a positive visit")
    row = seed(state, payload)
    t = visit*TICK
    windows = [(u, u-26, 26) for u in range(t-TICK, t+2*TICK+1, TICK)]
    used, ordinary = sample(row, windows, backend)
    i = 2 if ordinary[1][4] == "1" else 3
    point = t, t-26+i
    _, altered = sample(row, windows, backend, flip=point)
    if ordinary[:2] != altered[:2] or ordinary[0][i] == ordinary[1][i]:
        raise AssertionError("write timing")
    for observed, changed in zip(ordinary[2:], altered[2:]):
        if observed[i] == changed[i]:
            raise AssertionError("upper substitution")
        if any(a != b for k, (a, b) in enumerate(zip(observed, changed)) if k > 1 and k != i):
            raise AssertionError("unselected upper site changed")
    when = 2 if i == 2 else 3
    if when == 3 and ordinary[2][:2] != altered[2][:2]:
        raise AssertionError("R changed an earlier address")
    if any(a == b for a, b in zip(ordinary[when][:2], altered[when][:2])):
        raise AssertionError("lower choice unchanged")
    return used, point, windows[when][0], ordinary[when][:2], altered[when][:2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b", "u", "v"):
        parser.add_argument(name, type=int)
    parser.add_argument("--hand", default=0, type=int)
    parser.add_argument("--steps", default=8, type=int)
    parser.add_argument("--data", default="")
    parser.add_argument("--compare", type=int, help="flip the fresh U or V bit after this visit")
    args = parser.parse_args()
    try:
        start = State(args.a, args.b, args.u, args.v, args.hand)
        engine, trace = replay(start, args.steps, args.data)
        check = compare(start, args.compare, args.data) if args.compare is not None else None
    except ValueError as exc:
        parser.error(str(exc))
    print(f"{engine}  increments per four visits {start.rates}")
    print("  tick       A     B     U     V   hand  next increments")
    for i, row in enumerate(trace):
        print(f"{i*TICK:6}  {row.a:6}{row.b:6}{row.u:6}{row.v:6}      {row.hand}"
              f"    {'UV'[row.hand]} and {'BA'[row.pick]}")
    if check:
        _, (t, j), out, a, b = check
        print(f"Diagnostic flip at tick {t}, site {j}. XY at tick {out} changes from {a} to {b}.")
