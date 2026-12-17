#!/usr/bin/env python3
"""A stationary alarm for a guarded Rule 30 signal, sampled at every tick."""
from argparse import ArgumentParser
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import aim, digits
from research.double_tape.gapped.double_tape_gapped import stock
from research.double_tape.infinite.double_tape_infinite import block, infinite, inverse
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

STATION = 192
PATTERN = f"{70418:017b}"[::-1]


def finish(n):
    _natural(n)
    return 808*((14*n+1)//101+1)


def src(n):
    return 200+finish(n)-16*n


def _route(upper, n):
    """An inverse per eight ticks with the same finite upper input."""
    body = [block(i) for i in range(finish(n)//8-n)]
    contexts = []
    for _ in range(n):
        contexts.append(upper & 65535)
        upper = evolve(upper, 8)
    for context in reversed(contexts):
        for i, target in enumerate(body):
            context = body[i] = inverse(context, target)
    return "".join(f"{w:016b}"[::-1] for w in reversed(body))


@cache
def _tables():
    return (tuple(aim(w, 8, context, 1) for context in range(4) for w in range(256)),
            tuple(packed(stock(i, 8)) for i in range(101)))


def _rewind(bits, ticks):
    """Restore stock below the cut after ticks, without reading the raw signal.

    At each inverse, bytes are processed downwards. Once the two bits
    driving the next byte agree with stock and all remaining targets are
    stock, the rest of that infinite predecessor is already known.
    """
    inv, background = _tables()
    cut = 200-ticks
    driver = bytearray()
    for _ in range(ticks):
        driver.append(bits & 3)
        bits ^= (bits >> 1) | (bits >> 2)
    tail = bytearray()
    for t in reversed(range(ticks)):
        context = driver[t]
        for i, target in enumerate(tail):
            tail[i] = context = inv[((context & 3) << 8) | target]
        phase = cut+11*t-8*len(tail)
        while (context ^ background[phase % 101]) & 3:
            phase -= 8
            target = background[(phase+11) % 101]
            context = inv[((context & 3) << 8) | target]
            tail.append(context)
            assert 8*len(tail) <= 10*ticks+248
        while tail and tail[-1] == background[phase % 101]:
            tail.pop()
            phase += 8
    return "".join(f"{v:08b}"[::-1] for v in reversed(tail))


def mount(x, j, n):
    """The exact row of Cascade.Alarm.mount.

    If frame x (8*n) (j+1) is one, the first hit is at finish(n)-8
    when frame x (8*n) j is one. A zero excludes hits at every time.
    The lower preload reads only initial rays j through j+16*n-1.
    """
    ticks = finish(n)
    upper = packed(cone(x, j, j+16*n)) if n else 0
    route = _route(upper, n)
    assert len(route) == src(n)-(200-ticks)
    tail = _rewind(packed(route) | (upper << len(route)), ticks)
    start = 200-ticks-len(tail)
    end = max(j, x.start+len(x.data))
    top = cone(x, j, end)
    right = cone(x, end, end+len(x.right))
    return Row(tail+route+top, start=start, left=stock(start-101, 101)[::-1], right=right)


def hits(row, through, *, flip=None, backend="python"):
    """All times through a finite horizon. Optional physical edit at tick zero."""
    _natural(through)
    windows = [(t, STATION, len(PATTERN)) for t in range(through+1)]
    edit = None if flip is None else (0, flip)
    _, patterns = sample(row, windows, backend, flip=edit)
    return [t for t, pattern in enumerate(patterns) if pattern == PATTERN]


def terminal(b, q):
    """Watch the terminal borrow of an arbitrary base-four operand."""
    n = len(digits(b))
    return mount(infinite(b, q), -16*n, n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int)
    parser.add_argument("--hold", action="store_true")
    parser.add_argument("--extra", type=int, default=101)
    args = parser.parse_args()
    _natural(args.extra)
    n = len(digits(args.b))
    row = terminal(args.b, int(not args.hold))
    times = hits(row, finish(n)+args.extra)
    expected = None if args.hold or args.b else finish(n)-8
    first = times[0] if times else None
    assert first == expected
    print(f"station={STATION} pattern={PATTERN} through={finish(n)+args.extra} first_hit={first}")
