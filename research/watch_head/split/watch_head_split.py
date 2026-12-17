"""A recurring transfer with a direction cell and an unbounded lap count."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source


@dataclass(frozen=True)
class State:
    x: int
    y: int
    back: int = 0
    laps: int = 0

    def __post_init__(self):
        if (min(self.x, self.y, self.laps) < 0 or self.x+self.y == 0
                or self.back not in (0, 1)):
            raise ValueError("supply nonnegative counts, a positive total and direction 0 or 1")

    @property
    def total(self):
        return self.x+self.y

    @property
    def sending(self):
        return self.y if self.back else self.x

    def index(self, k):
        if k < self.total.bit_length():
            raise ValueError("the total must fit in the supplied width")
        return (1 << k)-1-self.sending+((2*self.laps+self.back) << k)

    def step(self):
        if not self.sending:
            return State(self.x, self.y, 1-self.back, self.laps+self.back)
        delta = 1 if self.back else -1
        return State(self.x+delta, self.y-delta, self.back, self.laps)


def period(k):
    return (1 << k)*((2 << k)+1)


def header(k, total):
    return "1"+f"{total:0{k}b}"[::-1]+"1"


def seed(state, width=None, backend="auto"):
    """Shift the finite header's orbit into ray coordinates at the chosen phase."""
    k = state.total.bit_length() if width is None else width
    t = period(k)*(state.index(k)+1)
    x = Row(header(k, state.total))
    _, (data,) = sample(x, [(t, -t, 2*t+k+2)], backend)
    return Row(data, -2*t)


@lru_cache(maxsize=32)
def _table(k, total, precision):
    """Clipped reference used for decoding, independent of the native orbit."""
    count = k+1+precision
    if precision < 1:
        raise ValueError("use at least one lap bit")
    m = 1 << k
    src = Source(header(k, total), m)
    offsets = src.distances(count)
    depth = offsets[-1]
    # A slow launch is an odd number of these short launches.
    rows = []
    v = int(src.data[::-1], 2) << depth
    for _ in range(1 << count):
        rows.append(v)
        for _ in range(m):
            v ^= (v >> 1) | (v >> 2)
    return offsets, rows


def decode(raw, k, precision):
    """Read the measured header and first k+1+precision taps of one launch."""
    head = raw[-k-2:]
    if head[0] != "1" or head[-1] != "1":
        raise ValueError("header endpoints absent")
    total = int(head[1:-1][::-1], 2)
    offsets, rows = _table(k, total, precision)
    depth = offsets[-1]
    if len(raw) != depth+k+2:
        raise ValueError("launch window has the wrong width")
    phase = 0
    for i, d in enumerate(offsets):
        expected = (rows[(phase*((2 << k)+1)) % len(rows)] >> (depth-d)) & 1
        phase |= (int(raw[depth-d]) ^ expected) << i
    n = (phase-1) % len(rows)
    remaining = (1 << k)-1-n % (1 << k)
    return total, remaining, (n >> k) & 1, n >> (k+1)


@dataclass(frozen=True)
class Report:
    command: int
    tick: int
    x: int
    y: int
    back: int
    laps: int | None
    old: int | None
    written: int | None
    target: str


def replay(state, commands, *, width=None, precision=3, flip=None, backend="auto"):
    """Check each launch, including delays between logical commands.

    A comparison flip replaces one completed direction write. Number
    reversals from zero. The comparison tracks both balances and the
    direction. It makes no assumption about the altered lap count.
    """
    if commands < 1:
        raise ValueError("supply a positive command count")
    k = state.total.bit_length() if width is None else width
    start = state.index(k)
    total, m, p = state.total, 1 << k, period(k)
    offsets, _ = _table(k, total, precision)
    depth, d, f = offsets[-1], offsets[k], offsets[k+1]
    if not (1 < d < f and (f+1)//2 < p):
        raise AssertionError("overlapping direction or lap writes")
    steps = {0: (0, state)}
    st, u = state, 0
    for i in range(commands):
        u += 1 if st.sending else m-total
        st = st.step()
        steps[u] = (i+1, st)
    edit = None
    edited = u+1
    if flip is not None:
        edited = state.sending+m*flip
        if flip < 0 or edited >= u:
            raise ValueError("the reversal must precede the last requested command")
        at = p*edited+(d+1)//2
        edit = (at, at-d)
    requests = []
    for j in range(u+1):
        t = j*p
        requests.append((t, t-depth, depth+k+2))
        requests.append((t+1, t-d, 1))
        for i in range(f//2+1):
            requests.append((t+i, t-i-1, 2))
        for offset in (d, f):
            at = t+(offset+1)//2
            requests.append((at, at-offset, 1))
    requests.sort()
    used, raw = sample(seed(state, k, backend), requests, backend, flip=edit)
    result = dict(zip(requests, raw))
    log = []
    last_q = last_lap = None
    for j in range(u+1):
        t = j*p
        window = result[t, t-depth, depth+k+2]
        s, a, b, count = decode(window, k, precision)
        low = m-1-(start+j) % m
        direction = (((start+j)//m) & 1) ^ (j > edited)
        if (s, a, b) != (total, low, direction):
            raise AssertionError(("launch", j, s, a, b))
        if j <= edited and count != ((start+j)//(2*m)) % (1 << precision):
            raise AssertionError(("lap", j, count))
        pulses = [result[t+i, t-i-1, 2] for i in range(f//2+1)]
        tests = [None] + [int(pulses[r//2][0]) if r & 1 else 1-int(pulses[r//2][1])
                          for r in range(1, f+1)]
        if (not any(tests[1:d])) != (a == 0) or ("1" not in window[depth-d+1:depth]) != (a == 0):
            raise AssertionError(("zero signal", j))
        if j < edited and (not any(tests[1:f])) != (a == 0 and b == 1):
            raise AssertionError(("lap enable", j))
        old = written = None
        target = ""
        if not a:
            old = int(window[depth-d])
            at = t+(d+1)//2
            written = int(result[at, at-d, 1])
            before, after = int(window[depth-d-1]), int(result[t+1, t-d, 1])
            if (old, tests[d], written, before ^ after) != (1-b, 1-b, b, old):
                raise AssertionError(("direction", j))
            if last_q is not None and old != last_q:
                raise AssertionError(("direction reread", j))
            target = f"{before}->{after}"
            last_q = written ^ (j == edited)
            if j < edited and b:
                at = t+(f+1)//2
                final = int(result[at, at-f, 1])
                if (tests[f], final) != (1-count % 2, count % 2):
                    raise AssertionError(("lap write", j))
                if last_lap is not None and tests[f] != last_lap:
                    raise AssertionError(("lap reread", j))
                last_lap = final
        if j in steps:
            i, expected = steps[j]
            x, y = (a, s-a) if not b else (s-a, a)
            same = (expected.x, expected.y) if j <= edited else (expected.y, expected.x)
            if (x, y) != same:
                raise AssertionError(("amounts", i, x, y))
            log.append(Report(i, t, x, y, b, count if j <= edited else None, old, written, target))
    return used, log


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--back", action="store_true", help="send from Y initially")
    parser.add_argument("--laps", type=int, default=0)
    parser.add_argument("--commands", type=int, default=14)
    parser.add_argument("--width", type=int)
    parser.add_argument("--precision", type=int, default=3, help="lap bits to recover")
    parser.add_argument("--flip", type=int, help="diagnostic only, reversal number from zero")
    args = parser.parse_args()
    try:
        initial = State(args.x, args.y, int(args.back), args.laps)
        used, trace = replay(initial, args.commands, width=args.width,
                             precision=args.precision, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(used, "diagnostic" if args.flip is not None else "ordinary",
          f"lap count modulo {1 << args.precision}")
    print("command   tick   X   Y   from   lap   control   adjacent")
    for e in trace:
        lap = "-" if e.laps is None else str(e.laps)
        change = "" if e.old is None else f"{e.old}->{e.written}"
        print(f"{e.command:7} {e.tick:6} {e.x:3} {e.y:3} {'XY'[e.back]:>6} {lap:>5} {change:>9} {e.target:>10}")
