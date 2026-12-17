#!/usr/bin/env python3
"""Replay two geometric counters and the zero-enabled three-bit update."""
from argparse import ArgumentParser

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.geometric.double_tape_geometric import Observation, _distance
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

PERIOD = 1034240
LEFT_UNIT = 202*512
RIGHT_UNIT = 1818*512
ENDPOINT = 202


def offset(w):
    return 202*(512*w+1)


def stock(start, width):
    """Repeat one stock period even for million-cell magnitudes."""
    return (_stock(start, 101)*((width+100)//101))[:width]


def code(b, up):
    """Rays 180 through 199 inclusive, packed from the low ray upwards."""
    _natural(b, up)
    if b >= 8 or up > 1:
        raise ValueError("expected a three-bit operand and a direction bit")
    return (599190 if up else 605954)+64*(b & 1)+8*((b >> 1) & 1)+(b >> 2)


def read(z):
    return ((z >> 6) & 1)+2*((z >> 3) & 1)+4*(z & 1)


def local(b, up, hit, tail):
    """Replay exactly the 29-bit light cone shared by the three outputs."""
    _natural(hit, tail)
    if hit > 1 or tail >= 32:
        raise ValueError("expected a flag and five upper bits")
    x = code(b, up) | (1 << 20) | ((1-hit) << 22) | (1 << 23) | (tail << 24)
    return read(x), (evolve(x, 1) >> 20) & 1, read(evolve(x, 11))


def unmarked(b, up, rounds=PERIOD//101):
    """Evolve the 21-cell program against its undisturbed period-101 tail."""
    _natural(rounds)
    x = code(b, up) | (1 << 20)
    upper = packed(stock(201+11*1928, 202)) << 21
    for _ in range(rounds):
        x = evolve(x | upper, 101) & ((1 << 21)-1)
    return x


def machine(a, n, b, up, *, spacing=None):
    """Construct the exact row of Direction.Gapped.machine."""
    w = a if spacing is None else spacing
    _natural(a, n, w)
    if a > w:
        raise ValueError("spacing must be at least the left input")
    program = f"{code(b, up):020b}"[::-1]
    left = 200+LEFT_UNIT*a
    right = ENDPOINT+RIGHT_UNIT*n
    start = stock(0, offset(w)+180)
    assert start[left] == "1" and stock(right+11*1928, 1) == "1"
    data = (start[:left]+"0"+start[left+1:]+program+"1"+
            stock(201+11*1928, right-201)+"0")
    return Row(data, left=stock(-101, 101)[::-1], right=stock(right+1+11*1928, 101))


def replay(a, n, b, up, *, spacing=None, through=None, shorten=None, backend="auto"):
    """Measure both endpoint distances, opening bits, firing ray and closing bits."""
    w = a if spacing is None else spacing
    x = machine(a, n, b, up, spacing=w)
    o = offset(w)
    final = n if shorten is None else shorten
    if shorten is not None:
        _natural(shorten)
        if shorten >= n:
            raise ValueError("new endpoint must be closer")
        j = o+ENDPOINT+RIGHT_UNIT*shorten
        assert x[j] == 1
        x = Row(x.data[:j]+"0"+x.data[j+1:], left=x.left, right=x.right)
    limit = final if through is None else through
    _natural(limit)
    if limit > final:
        raise ValueError("requested a step beyond the first zero")
    windows = []
    for i in range(limit+1):
        t = PERIOD*i
        low = o+t
        windows.extend([(t, 200, LEFT_UNIT*(a+i)+1),
                        (t, low+ENDPOINT, RIGHT_UNIT*(final-i)+1),
                        (t, low+180, 20),
                        (t+1, low+201, 1),
                        (t+11, low+191, 7)])
    _, raw = sample(x, windows, backend)
    results = []
    for i in range(limit+1):
        left, right, old, hit, new = raw[5*i:5*i+5]
        aa = _distance(left, stock(200, len(left)), LEFT_UNIT)
        nn = _distance(right, stock(ENDPOINT+11*1928, len(right)), RIGHT_UNIT)
        assert (aa, nn, packed(old)) == (a+i, final-i, code(b, up))
        entry = Observation(PERIOD*i, aa, nn, int(left[0]), read(packed(old)),
                            int(hit), read(packed(new)))
        assert (entry.left_positive, entry.old, entry.hit) == (aa != 0, b, nn == 0)
        assert entry.new == (entry.old+entry.hit*(1 if up else -1)) % 8
        results.append(entry)
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("b", type=int, choices=range(8))
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--through", type=int)
    parser.add_argument("--shorten", type=int)
    args = parser.parse_args()
    for result in replay(args.a, args.n, args.b, int(args.up), through=args.through,
                         shorten=args.shorten):
        print(result)
