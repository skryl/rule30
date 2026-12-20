"""Generated one-to-four marks and complete physical record replacement.

The one-cell and full-record comparisons answer different questions.
Only replacing a valid complete record is asserted to preserve the trit
protocol and give the alternate infinite pulse train.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import shuttle
from research.general.lamp_stop.loom import COMMANDS, seed
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed, evolve
from research.general.trit_latch.trit_latch import PATTERN, TRIT

AGES = (0, 1, 54)
PINS = ((0, 1, 2, 3, 5, 6, 7, 176), (0, 174, 1, 5, 8, 9, 11, 14),
        (1, 2, 98, 3, 10, 11, 12, 13, 15, 16, 17, 99, 21, 22, 23, 30,
         31, 32, 100, 33, 35, 36, 37, 41, 42, 43, 50, 120, 51, 52, 53, 55, 56, 57, 61, 62))
TAPS = (98, 99, 100, 120)


def view(m, k, t):
    return t, shuttle.anchor(m, k)+t, 206


def early(data, m, n, e):
    tape = "".join(shuttle.pick(data[view(m, k, AGES[e])], PINS[e], e == 0)
                   for k in range(n))
    phase = 4*int(data[view(m, 0, AGES[e])][4])
    return tape, phase


def fan(word, other=None, backend="auto"):
    """Check raw cells and both moving and fixed-site initial values."""
    cmd = shuttle.commands(word)
    m = len(cmd)
    row = seed(cmd, 1)
    bits = shuttle.tickets(word)
    n = len(bits)
    windows = [view(m, k, t) for t in AGES for k in range(n)]
    name, results = sample(row, windows, backend)
    data = dict(zip(windows, results))
    for k, b in enumerate(bits):
        u, v, w = (data[view(m, k, t)] for t in AGES)
        assert u[174:177] == "00"+b and v[174] == b
        assert shuttle.pick(u, TAPS, True) == "1000"
        assert shuttle.pick(u, [54+i for i in TAPS], True) == "1000"
        assert shuttle.pick(v, TAPS, True) == "1011"
        assert shuttle.pick(w, TAPS, True) == b*4
    assert tuple(early(data, m, n, e) for e in range(3)) == shuttle.source(word)[:3]
    if other is not None:
        if len(other) != len(word):
            raise ValueError("use equal lengths")
        changed = [k for k, (b, a) in enumerate(zip(bits, shuttle.tickets(other))) if b != a]
        for j, offset in enumerate((176, 174)):
            edits = [(j, shuttle.anchor(m, k)+j+offset) for k in changed]
            _, results = sample(row, windows, backend, flips=edits)
            edited = dict(zip(windows, results))
            for e in range(j+1, 3):
                assert early(edited, m, n, e) == shuttle.source(other)[e]
    return name


def start(m, j):
    return 1+110*m-326*(16*(j+1)+7)-2994


@lru_cache(maxsize=128)
def record(active, tick):
    """The same two local words apply at every length and position."""
    if not 0 <= tick <= 60:
        raise ValueError("certified record age must lie from 0 through 60")
    group = "00000201" if active else "10001010"
    frame = "1"+group+"0"
    stock = "".join(TRIT.packet(COMMANDS[int(c)]) for c in reversed(frame))
    bits = evolve(packed(stock), tick) >> (266-tick)
    return format(bits & ((1 << 2728)-1), "02728b")[::-1]


def flips(word, other, tick):
    """Exact changed sites, computed from the two local codewords alone."""
    if len(word) != len(other):
        raise ValueError("use equal lengths")
    m = len(shuttle.commands(word))
    mask = [i for i, (a, b) in enumerate(zip(record(False, tick), record(True, tick))) if a != b]
    return tuple((tick, start(m, j)+i) for j, (a, b) in enumerate(zip(word, other))
                 if a != b for i in mask)


@dataclass(frozen=True)
class Comparison:
    backend: str
    changes: int
    phase: int
    pulses: tuple


def replace(word, other, tick=54, periods=3, backend="auto"):
    """Exercise a complete local substitution on a separate comparison orbit."""
    cmd = shuttle.commands(word)
    m, n = len(cmd), len(shuttle.tickets(word))
    row = seed(cmd, periods)
    changes = flips(word, other, tick)
    t = 216*m
    end = t+21+17*periods-1
    windows = [(i, -6, 8) for i in range(end+1)]
    windows.extend((tick, start(m, j), 2728) for j in range(len(word)))
    windows.extend(shuttle.late(m, k) for k in range(n))
    windows.append(shuttle.last_phase(m))
    windows.sort()
    name, samples = sample(row, windows, backend, flips=changes)
    data = dict(zip(windows, samples))
    for j, b in enumerate(word):
        assert data[tick, start(m, j), 2728] == record(b == "1", tick)
    expected = shuttle.source(other)
    final = shuttle.stream_at(data, m, n)
    assert final == expected[3]
    pulses = tuple(i for i in range(end+1) if data[i, -6, 8] == PATTERN)
    assert pulses == (tuple(t+21+17*k for k in range(periods)) if shuttle.exhaustion(expected) else ())
    return Comparison(name, len(changes), final[1], pulses)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("other")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(fan(args.word, args.other, args.backend), "raw marks verified at 0, 1 and 54")
    for t in (0, 1, 10, 54, 60):
        print(t, replace(args.word, args.other, t, backend=args.backend))
