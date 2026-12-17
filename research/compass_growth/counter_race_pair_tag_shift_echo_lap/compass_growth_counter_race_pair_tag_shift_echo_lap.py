"""Perpetual cyclic-tag reappends along Rule 30 characteristics.

An optional passive scanner uses three one-cell-per-tick markers and
one cursor. The raw causal tests and the stationary alarm can be
checked separately. No observer writes to the ordinary trajectory.
"""

import argparse
from collections import deque
from dataclasses import dataclass
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import block
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import EMPTY
from research.compass_growth.counter_race_pair_tag_shift_column_nine.compass_growth_counter_race_pair_tag_shift_column_nine import direct
from research.compass_growth.counter_race_pair_tag_shift_echo.compass_growth_counter_race_pair_tag_shift_echo import P, rotate
from research.compass_growth.counter_race_pair_tag_shift_payload.compass_growth_counter_race_pair_tag_shift_payload import A, C, base
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary, compile_trace


PROGRAM = Program((A, A, A, P, A+P, P+P, "", A, A, A, "", ""))
U = {"0": A, "1": P}


@dataclass(frozen=True)
class Layout:
    n: int
    payload: str

    def __post_init__(self):
        r = len(self.payload)
        if (self.n < 0 or not binary(self.payload) or self.c < max(2*r, r+2)
                or block(self.n) != 2*self.c+r):
            raise ValueError("need block(n)=2c+r with r>0, c>=2r and c>=r+2")

    @property
    def c(self):
        return (block(self.n)-len(self.payload))//2

    @property
    def delay(self):
        return 22*self.c

    @property
    def width(self):
        return 22*(len(self.payload)-1)+3

    @property
    def x(self):
        return 44*block(self.n)+256+self.width+22

    @property
    def stop(self):
        return 22*(3*self.c+len(self.payload))

    def word(self, marked):
        data = "".join(C[x]+A for x in self.payload)
        return data+(A+P)*(self.c-len(self.payload))+("0" if marked else "")

    def contact(self, j, k):
        return k*self.delay+22*j+1, self.x+k*self.delay

    def cursor(self):
        return Cursor(self.x, self.x, self.x-11*self.c, self.x-22*len(self.payload), False, 0)


def trace(layout):
    """Ignored positions before bit two are chosen using bit one alone."""
    parts = []
    for j, bit in enumerate(layout.payload):
        parts.append("1"+bit+"0")
        if len(layout.payload) == 2 and j == 0 and bit == "1":
            parts.append("0001101000000000000")
        else:
            parts.append("0"*19)
    return "".join(parts)+"101"


def period(layout):
    """Return the verified moving-frame period, or reject this small geometry.

    Only the prefix up through the last real payload sample and
    one more cell needs to return. The triangular map on this prefix
    has power-of-two order, so test through the low bit of the delay.
    """
    mask = (1 << layout.width)-1
    x = z = int(compile_trace(trace(layout)).data, 2) & mask
    for step in range(1, (layout.delay & -layout.delay)+1):
        z = (z ^ ((z << 1) | (z << 2))) & mask
        if z == x:
            return step
    raise ValueError("the data prefix does not return after this delay")


def encode(layout, marked):
    period(layout)
    row = base(layout.n, layout.c+len(layout.payload), marked)
    strip = compile_trace(trace(layout)).data
    result = Row(row.data+strip, row.start, row.left)
    if result.start+len(result.data)-1 != layout.x:
        raise AssertionError("right edge misplaced")
    return result


class Cursor(NamedTuple):
    q: int
    front: int
    pivot: int
    stop: int
    sprint: bool
    stage: int

    @property
    def inside(self):
        return (not self.sprint and self.stop < self.q) or self.q == self.front

    def advance(self):
        rush = self.q == self.pivot or (self.sprint and self.q != self.front)
        q = self.q+(2 if rush else 0)
        edge = self.front+1
        return Cursor(q, edge, self.pivot+1, self.stop+1, rush,
                      min(2, self.stage+int(q == edge)))


def compose(stage, tilt, gate, bit):
    if stage == 0:
        return C[bit]+A if gate else A+P
    a = U[bit] if gate and (stage == 1 or tilt) else A
    b = P if gate and stage == 1 else A
    return rotate(a, tilt)+rotate(b, tilt)


def observe(cursor, clock, data):
    """Raw streams and the initial marker positions are the only inputs.

    The oldest relevant sample is eight ticks old. Empty string
    signals the end of the queue, and None is an idle tick.
    """
    buf = deque(maxlen=9)
    word = ""
    odd = False
    for a, b in zip(clock, data, strict=True):
        buf.append((cursor.stage, cursor.inside and b == "1", b))
        cursor = cursor.advance()
        word = (word+a)[-9:]
        token = direct(word)
        if token == EMPTY:
            yield ""
            return
        if token.gate != 1:
            yield None
            continue
        odd = not odd
        if not odd:
            yield None
            continue
        stage, gate, _ = buf[0]
        yield compose(stage, token.head == "0", gate, buf[1][2])


class Trial(NamedTuple):
    clock: str
    data: str
    reports: tuple
    alarms: tuple


def measure(layout, marked, through, backend, flip=None):
    cursor = layout.cursor()
    windows = []
    for t in range(through+1):
        windows.extend(((t, 8, 1), (t, cursor.q, 1)))
        cursor = cursor.advance()
    _, samples = sample(encode(layout, marked), windows, backend, flip=flip)
    if flip:
        # sample() records the unedited cell on the intervention tick.
        for i in (2*flip[0], 2*flip[0]+1):
            if windows[i][:2] == flip:
                samples[i] = str(1-int(samples[i]))
    clock = "".join(samples[::2])
    data = "".join(samples[1::2])
    alarms = tuple(clock.find(p)+len(p)-1 if p in clock else None
                   for p in ("10100101", "1111"))
    return Trial(clock, data, tuple(observe(layout.cursor(), clock, data)), alarms)


def verify(layout, marked, trial):
    """Check every ordinary pop and the producer of each selected high."""
    if trial.alarms != ((None, None) if marked else (layout.stop+8, layout.stop+11)):
        raise AssertionError(("alarm", trial.alarms))
    queue = deque((bit, -1, i) for i, bit in enumerate(layout.word(marked)))
    items = []
    for t, word in enumerate(trial.reports):
        if t < 8 or (t-8) % 22:
            if word is not None:
                raise AssertionError(("off clock", t, word))
            continue
        if not queue:
            if marked or t != layout.stop+8 or word != "":
                raise AssertionError(("empty", t, word))
            break
        if not word or len(word) != 12:
            raise AssertionError(("missing pair", t, word))
        for x in word:
            item = queue.popleft()
            if item[0] != x:
                raise AssertionError(("head", t, item, x))
            i = len(items)
            items.append(item)
            app = PROGRAM.rules[i % 12] if x == "1" else ""
            queue.extend((b, i, j) for j, b in enumerate(app))
    if not marked and (queue or trial.reports[-1] != ""):
        raise AssertionError("terminal report missing")
    for j, x in enumerate(layout.payload):
        producer = 12*j+4+int(x)
        if items[producer][0] != "1" or PROGRAM.rules[producer % 12] != U[x]+P:
            raise AssertionError(("first", j, producer))
        k = 1
        while True:
            i = 12*(layout.c*k+j)+2*int(x)+int(marked)
            if i >= len(items):
                break
            if items[i] != ("1", producer, 2*int(x)):
                raise AssertionError(("ancestry", j, k, i, items[i]))
            if not marked:
                break
            if PROGRAM.rules[i % 12] != U[x]:
                raise AssertionError(("wrong appendant", i))
            producer = i
            k += 1
    return tuple(items)


def replay(n, payload, marked=True, *, laps=6, backend="auto"):
    layout = Layout(n, payload)
    if laps < 1:
        raise ValueError("expected at least one return")
    through = (laps*layout.delay+22*(len(payload)-1)+8 if marked else layout.stop+11)
    trial = measure(layout, marked, through, backend)
    return trial, verify(layout, marked, trial)


class Change(NamedTuple):
    edit: tuple
    samples: tuple
    before: str
    after: str
    choices: tuple


def interrupt(n, payload, j, d, *, laps=6, backend="auto"):
    """Flip one point d steps east of the first exposure in the marked run."""
    layout = Layout(n, payload)
    if laps < 1 or not 0 <= j < len(payload) or not 0 <= d <= laps*layout.delay:
        raise ValueError("expected a valid bit and offset in the observed flight")
    points = tuple(layout.contact(j, k) for k in range(laps+1))
    flip = points[0][0]+d, layout.x+d
    through = points[-1][0]+7
    clean, edited = (measure(layout, True, through, backend, f) for f in (None, flip))
    if clean.clock != edited.clock:
        raise AssertionError("a data edit reached the clock")
    values = []
    choices = []
    for k, (t, q) in enumerate(points):
        if q != layout.x+t-22*j-1:
            raise AssertionError("off the unit-speed ray")
        x = str(int(payload[j]) ^ int(k*layout.delay >= d))
        if clean.data[t] != payload[j] or edited.data[t] != x:
            raise AssertionError(("raw contact", j, k))
        if clean.data[t-22*j-1:t] != edited.data[t-22*j-1:t]:
            raise AssertionError(("earlier contact", j, k))
        got = edited.reports[t+7]
        expected = compose(min(k, 2), k > 0, True, x)
        if got != expected:
            raise AssertionError(("edited report", j, k, got, expected))
        choices.append(got)
        values.append(x)
    return Change(flip, points, payload[j]*len(points), "".join(values), tuple(choices))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("payload")
    cli.add_argument("--n", type=int)
    cli.add_argument("--laps", type=int, default=6)
    cli.add_argument("--finite", action="store_true")
    cli.add_argument("--interrupt", nargs=2, type=int, metavar=("BIT", "DISTANCE"))
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    n = (0 if len(args.payload) == 1 else 19) if args.n is None else args.n
    g = Layout(n, args.payload)
    trial, items = replay(n, args.payload, not args.finite, laps=args.laps, backend=args.backend)
    print("first station", g.x, "delay", g.delay, "prefix period", period(g))
    print("commands", len(items), "alarms", trial.alarms)
    if args.interrupt:
        print(interrupt(n, args.payload, *args.interrupt, laps=args.laps, backend=args.backend))
