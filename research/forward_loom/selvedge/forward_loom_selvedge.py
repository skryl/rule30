"""Run a finite stationary program on the same period-101 background at every size."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SPIN, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_nine.hidden_tile_holly_nine import SEND
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, OPS, PERIOD, advance,
                                          expand, pack_turn, packet)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def stock_word(offset, length):
    period = "".join(str(stock(j+offset)) for j in range(101))
    return (period*((length+100)//101))[:length]


def padding(n):
    """At most twenty silent turns and four extra spins."""
    if n < 0:
        raise ValueError("expected a nonnegative length")
    r = (n+96) % 101
    c = 0 if r == 0 or r > 80 else 4 if r <= 17 else 3 if r <= 38 else 2 if r <= 59 else 1
    p = (101-21*c-r) % 101
    assert p <= 20 and (54*(n+p)+23*c) % 101 == 68
    return p, c


def split(op):
    if isinstance(op, int):
        if op in range(9):
            return *OPS[op], op == 8
        raise ValueError("expected instruction digits 0 through 8")
    return op


@dataclass(frozen=True)
class Panel:
    data: str
    release: int
    spins: int
    turns: int
    overlap: int

    def board(self, phase):
        if phase not in range(9):
            raise ValueError("choose a phase between 0 and 8")
        # Stock at absolute site j is bit(j + 95 + 16).
        left = "".join(str(stock(111-len(self.data)-1-j)) for j in range(101))
        return Row(self.data+packet(phase), -len(self.data), left=left)


def assemble(control, spins, width, backend):
    target = stock_word(13-width, width-24)+word(0xbbab41, 24)
    y = preload(target, 640, (0,), backend)
    y = load((SPIN,)*spins+SEND, y+"0"*1280, backend)
    for op in reversed(control):
        y = pack_turn(*split(op), y, backend)
    return y


@lru_cache(maxsize=2)
def panel(ops, backend="auto"):
    for op in ops:
        split(op)
    p, c = padding(len(ops))
    control = ops+(0,)*p
    release = PERIOD*len(control)+13*c+887
    margin = 802+25*release
    width = 12*release
    while True:
        y = assemble(control, c, width, backend)
        stock_prefix = stock_word(111-len(y), 2*release)
        if y.startswith(stock_prefix):
            return Panel(y[2*release:], release, c, len(control), 2*release)
        if len(y) >= margin:
            return Panel(y[-margin:], release, c, len(control), 0)
        width = min(2*width, margin)


@dataclass(frozen=True)
class Orbit:
    backend: str
    phases: tuple
    alarms: tuple
    width: int
    release: int
    column: str


def trace(ops, phase):
    phases, events = [phase], []
    for k, op in enumerate(ops):
        pre, post, alt = split(op)
        mid = advance(pre, phase)
        if len(expand(pre)) == 5 and mid == 0:
            events.append(k*PERIOD+ANCHOR)
        phase = advance(post, (ALTERNATE if alt else ARRIVE)[mid])
        phases.append(phase)
    return tuple(phases), tuple(events)


def replay(ops, phase, *, following=5000, backend="auto"):
    """Check each register, all spatial anchors and every observed sensor tick."""
    if following < 4096 or phase not in range(9):
        raise ValueError("choose phase 0 through 8 and at least 4096 following ticks")
    ops = tuple(ops)
    p = panel(ops, backend)
    path = ops+(0,)*(p.turns-len(ops))
    phases, expected = trace(path, phase)
    row = p.board(phase)
    points = [(k*PERIOD, 0, 11) for k in range(p.turns+1)]
    points.extend((k*PERIOD+ANCHOR, START, len(SPATIAL)) for k in range(p.turns))
    points.extend((t, SENSOR, 1) for t in range(p.release+following))
    points.sort()
    actual, data = sample(row, points, backend)
    for (t, j, _), s in zip(points, data):
        if j == 0 and not s.startswith(packet(phases[t//PERIOD])):
            raise AssertionError((t, s, phases[t//PERIOD]))
    spatial = tuple(t for (t, j, _), s in zip(points, data) if j == START and s == SPATIAL)
    column = "".join(s for (_, j, _), s in zip(points, data) if j == SENSOR)
    if expected != spatial or expected != tuple(starts(column)):
        raise AssertionError((expected, spatial, tuple(starts(column))))
    for t in range(p.release, len(column)):
        if int(column[t]) != stock(111+SENSOR+10*t):
            raise AssertionError(("wrong final stock", t))
    return Orbit(actual, phases, expected, len(p.data), p.release, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="instruction digits 0 through 8")
    parser.add_argument("phase", type=int, choices=range(9), nargs="?", default=4)
    parser.add_argument("--following", type=int, default=5000)
    args = parser.parse_args()
    try:
        z = replay(tuple(map(int, args.program)), args.phase, following=args.following)
    except ValueError as exc:
        parser.error(str(exc))
    print(z.backend, "patch starts at", -z.width, "release", z.release)
    print("register", z.phases, "starts", z.alarms, "observed ticks", len(z.column))


if __name__ == "__main__":
    main()
