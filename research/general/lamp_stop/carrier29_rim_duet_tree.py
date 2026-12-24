"""Cascaded two-input choices at one stationary Rule 30 receiver.

Each node contains two literal bits. A balanced suffix fixes the cost
of a completed subtree, independent of every bit in it. The encoder
takes no path, gate output or observation time as input.
"""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_fan as fan
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


class Span(NamedTuple):
    width: int
    ticks: int

    @property
    def drift(self):
        return self.width-self.ticks

    @property
    def units(self):
        assert self.drift > 0 and self.drift % 29 == 0
        return self.drift//29


def pads(r):
    return (7+5*r) % 29


def size(r):
    return Span(3037+481*r+715*pads(r), 2181+344*r+488*pads(r))


def trim(r):
    return (9-3*r) % 29


@cache
def span(d):
    """Space and complete travel time of one full binary subtree."""
    if d < 0:
        raise ValueError("negative depth")
    if not d:
        return Span(2*fan.WIDTH, 29*183)
    child = span(d-1)
    r = child.units
    a, b = size(r), size(trim(r))
    return Span(3*a.width+2*child.width+b.width,
                3*a.ticks+2*child.ticks+b.ticks+29*r)


@cache
def panel(r, a, b):
    if a not in (0, 1) or b not in (0, 1) or r < 0:
        raise ValueError("expected two literal bits and a nonnegative width")
    code = (fan.PAD*2+fan.FAN[a]+route.GATE[b]+pair.USE*r
            + pair.RELEASE+fan.PAD*pads(r))
    word = pair.field(code, 23)
    assert code.count("0") % 29 == 0 and len(word) == size(r).width
    return word


def align(depth):
    """Place the terminal reply at site -480 and fix the eastern phase."""
    drift = sum(size(span(i).units).drift for i in range(depth))
    for q in range(54):
        shift = size(q).drift+drift
        if shift % 35 == 0:
            return q, shift
    raise AssertionError("missing phase")


def check(commands, leaves):
    n = len(binary(leaves))
    if not n or n & (n-1) or len(commands) != n-1:
        raise ValueError("supply 2^d leaves and 2^d-1 two-bit commands")
    if any(len(binary(cmd)) != 2 for cmd in commands):
        raise ValueError("a command has two bits")
    return n.bit_length()-1


def wall(depth):
    """Align the permanent western stock independently of the tree data."""
    q, shift = align(depth)
    gap = span(depth).width+size(q).width-shift
    r = (24+22*gap) % 29
    r += 29*((-70*((gap+size(r).width)//29)) % 129)
    assert (gap+size(r).width) % fan.WIDTH == 0 and 0 <= r < fan.WIDTH
    return r


def board(commands, leaves, fire=True):
    """Breadth-first command order. All initial bits are literal or constant."""
    d = check(commands, leaves)
    q, shift = align(d)

    def encode(i, level):
        if not level:
            b = int(leaves[i-len(commands)])
            return fan.cell(1-b)+fan.cell(b)
        a, b = map(int, commands[i])
        r = span(level-1).units
        # Westernmost rays are the first characters in a physical row.
        return "".join((panel(trim(r), 0, 0), panel(r, 1-a, 1),
                        panel(r, a, 1-b), encode(2*i+2, level-1),
                        encode(2*i+1, level-1), panel(r, a, b)))

    east = pair.counter.board("", fire)
    west = panel(wall(d), 0, 0)+encode(0, d)+panel(q, 0, 0)
    return Row(west+east.data, shift-1-len(west), fan.cell(1)[::-1], east.right)


def detections(depth):
    """All possible leaf reply dates, independent of the command bits."""
    q, _ = align(depth)
    base = fan.TICK+size(q).ticks
    dates = [base]
    for j in range(depth):
        c = span(j)
        t = size(c.units).ticks
        dates = [x+t for x in dates]+[x+t+c.width for x in dates]
    return dates


def logical(commands, leaves):
    """Independent source evaluator. Used to check the physical result."""
    i = 0
    for _ in range(check(commands, leaves)):
        a, b = map(int, commands[i])
        i = 2*i+1+((1-a) & b)
    return i-len(commands)


def inspect(commands, leaves, edits=()):
    """Compute locations for a diagnostic run with the indicated levels toggled.

    The native simulation applies each toggle after reading its tick.
    The normal receiver does not use these locations or a decoded path.
    """
    d = check(commands, leaves)
    if len(set(edits)) != len(edits) or any(not 0 <= j < d for j in edits):
        raise ValueError("edit distinct internal levels only")
    q, shift = align(d)
    t = size(q).ticks
    shift -= size(q).drift
    i, sites, flags, flips = 0, [], [], []
    for j in range(d):
        c = span(d-1-j)
        step = size(c.units)
        a, b = map(int, commands[i])
        sites.append((t+fan.TICK, shift+fan.PIN, 1))
        if j in edits:
            flips.append(sites[-1][:2])
            a = 1-a
        f = (1-a) & b
        flags.append(f)
        sites.append((t+2043, shift-796, 1))
        i = 2*i+1+f
        t += step.ticks+c.width*f
        shift -= step.drift
    return flips, sites, flags, i-len(commands)


def observe(commands, leaves, backend="auto", *, edits=(), fire=True):
    if not fire and edits:
        raise ValueError("a disabled board has no live gate to edit")
    row = board(commands, leaves, fire)
    dates = detections(check(commands, leaves))
    flips = inspect(commands, leaves, edits)[0] if edits else []
    hits = []
    for bit, word in enumerate(fan.FIRST):
        engine, t = first(row, word, dates[-1], backend, site=fan.SITE, flips=flips)
        if t is not None:
            hits.append((t, bit))
    if not fire:
        if hits:
            raise AssertionError(("unexpected reply", hits))
        return engine, None, None, None
    if not hits:
        raise AssertionError("no reply")
    tick, answer = min(hits)
    _, sites, flags, i = inspect(commands, leaves, edits)
    if not edits and i != logical(commands, leaves):
        raise AssertionError("wrong path")
    if (tick, answer) != (dates[i], int(leaves[i])):
        raise AssertionError((hits, i, dates[i], leaves[i]))
    if sites:
        _, raw = sample(row, sites, backend, flips=flips)
        node = 0
        for j, f in enumerate(flags):
            if raw[2*j] != commands[node][0] or int(raw[2*j+1]) != 1-f:
                raise AssertionError((node, raw, flags, edits))
            node = 2*node+1+f
    return engine, tick, answer, i


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves")
    parser.add_argument("commands", nargs="*")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", type=int, action="append", default=[])
    parser.add_argument("--idle", action="store_true")
    args = parser.parse_args()
    print(observe(args.commands, args.leaves, args.backend, edits=args.edit, fire=not args.idle))
