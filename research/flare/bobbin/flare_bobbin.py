"""Bobbin's moving FIFO and a generated Flare entrance on one orbit.

The pair of moving cells needs external calibration and launch dates.
The separate clock-break observer at site 2 uses neither.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_port.compass_queue_flare_port import advance
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, scan, pop
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TAG = (5, 1, 2, 3, 6)
EMPTY_TAG = (16, 4, 0, 8, 12)
DIGIT = (5, 3, 2, 1, 4)


def value(s):
    if not s.ones:
        return EMPTY_TAG[s.write]
    return TAG[s.write]+sum(DIGIT[r] << (3*j+3) for j, r in enumerate(s.ones))


def exchange(z):
    return ((z >> 3) & 7) | ((z & 7) << 3) | (z & ~63)


def fuel(s):
    return 0xFAD99E78 | ((0xEB ^ exchange(value(s))) << 32)


def age(k, s):
    return (5+2*value(s)) << (3*k)


def install(n, tape):
    s = scan(0, tape)
    return Row(f"{fuel(s):b}"[::-1], 9+13*natural(n), LEFT)


def check():
    words = {0x3AD99E78}
    for t in range(29):
        words = advance(words, t, 30)
    if {w & 0x3FFFFF for w in words} != {0xF0737}:
        raise AssertionError("entrance")
    return len(words)


def tap(x, j):
    shift = 1 << j
    left = x.start-143-2*shift
    z = sum(x[i] << (i-left) for i in range(left, x.start+len(x.data)))
    d = z ^ evolve(z, shift)
    if not d:
        raise AssertionError("missing tap")
    return left+d.bit_length()-1


@dataclass(frozen=True)
class Visit:
    tick: int
    sites: tuple
    raw: str
    reference: str
    empty: bool


@dataclass(frozen=True)
class Report:
    tape: str
    backend: str
    visits: tuple
    first_00_end: int | None
    through: int


def probes(x, tape, horizon):
    s = scan(0, tape)
    base = age(0, s)
    k = 0
    while (t := age(k, s)-base) <= horizon:
        delta = ((5 << (3*k))-base) % (1 << (3*k+3))
        offsets = (tap(x, 3*k+1), tap(x, 3*k+2))
        yield t, delta, offsets, not s.ones
        if not s.ones:
            break
        s = pop(s)
        k += 1


def replay(n, tape, *, through=1400, backend="auto"):
    x = install(n, tape)
    if natural(through) < 29:
        raise ValueError("include at least 29 ticks for the entrance")
    visits = tuple(probes(x, tape, through))
    queries = [(i, 2, 1) for i in range(through+1)]
    queries.append((29, x.start, 22))
    for t, delta, offsets, _ in visits:
        for clock in (t, delta):
            queries.extend((clock, clock+r, 1) for r in offsets)
    queries.sort()
    name, raw = sample(x, queries, backend)
    obs = dict(zip(queries, raw, strict=True))
    if int(obs[29, x.start, 22][::-1], 2) != 0xF0737:
        raise AssertionError("new entrance")
    trace = "".join(obs[i, 2, 1] for i in range(through+1))
    end = first_end(trace, "00")
    if end != first_break(trace):
        raise AssertionError("heartbeat")
    rows = []
    for t, delta, offsets, empty in visits:
        current = "".join(obs[t, t+r, 1] for r in offsets)
        ref = "".join(obs[delta, delta+r, 1] for r in offsets)
        if (current == ref) != empty:
            raise AssertionError((t, current, ref, empty))
        rows.append(Visit(t, tuple(t+r for r in offsets), current, ref, empty))
    return Report(tape, name, tuple(rows), end, through)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="0")
    p.add_argument("--raw", action="store_true", help="interpret bits as the raw tag tape")
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--through", type=int, default=1400)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print("30-bit windows after 29 ticks", check())
    literal = args.bits if args.raw else load(args.bits)
    print(replay(args.station, literal, through=args.through, backend=args.backend))
