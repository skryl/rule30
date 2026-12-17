#!/usr/bin/env python3
"""Two geometric magnitudes and a signed, zero-enabled two-bit update."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.direction.double_tape_direction import word
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

PERIOD = 129280
LEFT_UNIT = 202*64
RIGHT_UNIT = 1818*64
ENDPOINT = 1885+1818*2


def offset(w):
    return 202*(64*w+1)


def stock58(start, width):
    return _stock(start+11*58, width)


def initial17(b, up):
    """The control word is independent of both geometric magnitudes."""
    _natural(b, up)
    if b >= 4 or up > 1:
        raise ValueError("expected a two-bit operand and a direction bit")
    start = 4*word(1, up, 0, 1-up, 1-up)+2*(b % 2)+b//2
    x = start | (packed(_stock(201, 116)) << 17)
    return evolve(x, 58) & 131071


def geometric(a, n, b, up, *, spacing=None):
    """Exact physical initial row of Direction.geometric."""
    w = a if spacing is None else spacing
    _natural(w, a, n)
    if a > w:
        raise ValueError("spacing must be at least the left input")
    o = offset(w)
    left = list(_stock(0, o+184))
    assert left[200+LEFT_UNIT*a] == "1"
    left[200+LEFT_UNIT*a] = "0"
    right = ENDPOINT+RIGHT_UNIT*n
    assert stock58(right, 1) == "1"
    data = "".join(left)+f"{initial17(b, up):017b}"[::-1]+stock58(201, right-201)+"0"
    return Row(data, left=_stock(-101, 101)[::-1], right=stock58(right+1, 101))


@dataclass(frozen=True)
class Observation:
    tick: int
    a: int
    n: int
    left_positive: int
    old: int
    hit: int
    new: int


def _distance(bits, phase, unit):
    diff = packed(bits) ^ packed(phase)
    if not diff:
        raise AssertionError("missing endpoint")
    i = (diff & -diff).bit_length()-1
    result, rem = divmod(i, unit)
    assert rem == 0
    return result


def _operand(bits):
    return int(bits[1])+2*int(bits[0])


def replay(a, n, b, up, *, spacing=None, through=None, shorten=None, backend="auto"):
    """Sample one exact light cone. Optional one-cell change at tick zero."""
    w = a if spacing is None else spacing
    row = geometric(a, n, b, up, spacing=w)
    o = offset(w)
    if shorten is not None:
        _natural(shorten)
        if shorten >= n:
            raise ValueError("new endpoint must be closer")
        j = o+ENDPOINT+RIGHT_UNIT*shorten
        assert row[j] == 1
        row = Row(row.data[:j]+"0"+row.data[j+1:], left=row.left, right=row.right)
    final = n if shorten is None else shorten
    limit = final if through is None else through
    _natural(limit)
    if limit > final:
        raise ValueError("requested a step beyond the first zero")
    windows = []
    for i in range(limit+1):
        t = PERIOD*i
        low = t+o
        windows.extend([(t, 200, LEFT_UNIT*(a+i)+1),
                        (t, low+ENDPOINT, RIGHT_UNIT*(n-i)+1),
                        (t+24, low+24+184, 2),
                        (t+5911, low+5911+200, 1),
                        (t+5922, low+5922+184, 2)])
    _, raw = sample(row, windows, backend)
    results = []
    for i in range(limit+1):
        left, right, old, hit, new = raw[5*i:5*i+5]
        aa = _distance(left, _stock(200, len(left)), LEFT_UNIT)
        nn = _distance(right, stock58(ENDPOINT, len(right)), RIGHT_UNIT)
        entry = Observation(PERIOD*i, aa, nn, int(left[0]), _operand(old), int(hit), _operand(new))
        assert (aa, nn) == (a+i, final-i)
        assert (entry.left_positive, entry.old, entry.hit) == (aa != 0, b, nn == 0)
        assert entry.new == (entry.old+entry.hit*(1 if up else -1)) % 4
        results.append(entry)
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("b", type=int, choices=range(4))
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--through", type=int)
    parser.add_argument("--shorten", type=int)
    args = parser.parse_args()
    for row in replay(args.a, args.n, args.b, int(args.up), through=args.through,
                      shorten=args.shorten):
        print(row)
